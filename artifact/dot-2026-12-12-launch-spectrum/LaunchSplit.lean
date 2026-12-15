import LaunchSlots

/-!
# Decomposing the actual ink at a launch

The fourth and fifth fields of Layout recover the two exact black
counts. The extra list itself is the same on both sides: only a
live cell changed. No state outside the two snapshots is required
to be confined to either square.
-/
namespace LangtonsAnt.Onset.Cost

def inverse (s : State) (U : Nat) (v q : Point) :=
  rotatePoint (inverseRotation (run s U).dir) (subPoint (addPoint q v) (run s U).pos)

theorem chart_onto (s : State) (U : Nat) (v q : Point) :
    chart s U v (inverse s U v q)=q := by
  simp only [chart,inverse,inverse_rotatePoint]
  apply Prod.ext <;> simp only [subPoint,addPoint] <;> omega

variable {s : State} {t g i : Nat} {b : Caps} {a e l : List Point}

theorem pull {w : State} {U m r : Nat} {v p : Point}
    (hp : w.pos=chart s U v p) (h : Whole w m r) :
    ∃ l : List Point, l.Nodup ∧ l.length=m ∧
      (∀ q, q ∈ l ↔ w.board (chart s U v q)=true) ∧
      ∀ q ∈ l, Near p q r := by
  obtain ⟨x,hx,hl,hc,hr⟩ := h
  have hm : ∀ q, q ∈ x.map (inverse s U v) ↔ chart s U v q ∈ x := by
    intro q
    constructor
    · intro hq
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
      rwa [chart_onto]
    · intro hq
      exact List.mem_map.mpr ⟨_,hq,(chart_iso s U v).injects (chart_onto s U v _)⟩
  refine ⟨x.map (inverse s U v),?_,by rw [List.length_map,hl],
    fun q => (hm q).trans (hc _),?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ hx
    intro u z hne he
    apply hne
    simpa only [chart_onto] using congrArg (chart s U v) he
  · intro q hq
    apply ((chart_iso s U v).near p q r).mp
    rw [← hp]
    exact hr _ ((hm q).mp hq)

theorem attach (ha : a.Nodup) (hl : ∀ p ∈ a, Active i p)
    (he : e.Nodup) (hd : ∀ p ∈ e, ¬ Active i p) :
    (a ++ e).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨ha,he,?_⟩
  intro p hp q hq eq
  subst q
  exact hd p hq (hl p hp)

theorem decompose (hl : ∀ p ∈ a, Active i p)
    (hc : ∀ p, Active i p → (p ∈ l ↔ p ∈ a))
    (he : ∀ p, p ∈ e ↔ ¬ Active i p ∧ p ∈ l) (p : Point) :
    p ∈ l ↔ p ∈ a ++ e := by
  rw [List.mem_append,he]
  by_cases h : Active i p
  · simp only [h,not_true_eq_false,false_and,or_false,hc p h]
  · have hn : p ∉ a := fun ha => h (hl p ha)
    simp [h,hn]

structure Layout (s : State) (t g : Nat) (v : Point) (b : Caps) (e : List Point) : Prop where
  clean : e.Nodup
  room : e ⊆ slots (103-g) b.r₀ b.r₁
  first : ∀ p, (run s t).board (chart s (t+1+g) v p)=true ↔ p ∈ front (103-g) ++ e
  count₀ : b.m₀=(front (103-g)).length+e.length
  count₁ : b.m₁=(mask (103-g)).length+e.length
  next : ∀ p, (run s (t+1)).board (chart s (t+1+g) v p)=true ↔ p ∈ mask (103-g) ++ e

theorem split_actual (hp : Physical s (t+1)) (hc : Canonical s (t+1+g))
    (hm : Both s t b) {v : Point} (hs : StandardHighwayFrom s (t+1+g) v) :
    ∃ e, Layout s t g v b e := by
  obtain ⟨_,hh,_⟩ := any_gap hp hc (by omega)
  let i := 103-g
  have hi : i+1<104 := by unfold i;omega
  have hi' : i<104 := by omega
  have hi₀ : t+104-(t+1+g)=i := by unfold i;omega
  have hx := position hp hc hs 0
  have hy := position hp hc hs 1
  simp only [hi₀,Nat.add_zero,dial_eq hi'] at hx
  rw [hi₀,dial_eq hi] at hy
  obtain ⟨x,hx₀,hx₁,hx₂,hx₃⟩ := pull hx hm.1
  obtain ⟨y,hy₀,hy₁,hy₂,hy₃⟩ := pull hy hm.2
  let z := x.filter fun p => decide (¬RayHit i p)
  have hz₀ : z.Nodup := hx₀.filter _
  have hz : ∀ p, p ∈ z ↔ ¬ Active i p ∧ p ∈ x := by
    intro p
    rw [show z=x.filter (fun p => decide (¬RayHit i p)) from rfl,
      List.mem_filter,decide_eq_true_iff,ray_iff,and_comm]
  have hz' : ∀ p, p ∈ z ↔ ¬ Active i p ∧ p ∈ y := by
    intro p
    rw [hz,hx₂,hy₂]
    apply and_congr_right
    intro hn
    have hn' : p ≠ dial i := by
      intro h
      exact hn ⟨0,by rw [Nat.add_zero,dial_eq hi',h]⟩
    have hn'' : chart s (t+1+g) v p ≠ (run s t).pos := by
      rw [hx]
      exact fun h => hn' ((chart_iso _ _ _).injects h)
    rw [run_succ,step]
    simp only [flip_other _ hn'']
  have hx' : ∀ p, Active i p → (p ∈ x ↔ p ∈ front i) := by
    intro p h
    rw [hx₂,front_exact hi']
    have hb := before_agreement hp hc hs (p:=p) (by rwa [hi₀])
    rw [hi₀] at hb
    rw [hb,and_iff_right h]
  have hy' : ∀ p, Active i p → (p ∈ y ↔ p ∈ mask i) := by
    intro p h
    rw [hy₂,mask_exact hi']
    have hb := active_agreement hp hc hs (p:=p) (by rwa [hi₀])
    rw [hi₀] at hb
    rw [hb,and_iff_right h]
  have hf : ∀ p ∈ front i, Active i p := fun p h => ((front_exact hi' p).mp h).1
  have hb : ∀ p ∈ mask i, Active i p := fun p h => ((mask_exact hi' p).mp h).1
  have hd : ∀ p ∈ z, ¬ Active i p := fun p h => ((hz p).mp h).1
  have ex := decompose hf hx' hz
  have ey := decompose hb hy' hz'
  refine ⟨z,hz₀,?_,fun p => (hx₂ p).symm.trans (ex p),?_,?_,
    fun p => (hy₂ p).symm.trans (ey p)⟩
  · intro p h
    apply (slots_mem _ _ _ _).mpr
    exact ⟨hx₃ _ ((hz p).mp h).2,hy₃ _ ((hz' p).mp h).2,hd p h⟩
  · have eq := ((List.perm_ext_iff_of_nodup hx₀
      (attach (paint_nodup (unroll_clean _) _ _) hf hz₀ hd)).mpr ex).length_eq
    rw [List.length_append,hx₁] at eq
    exact eq
  · have eq := ((List.perm_ext_iff_of_nodup hy₀
      (attach (unroll_clean _) hb hz₀ hd)).mpr ey).length_eq
    rw [List.length_append,hy₁] at eq
    exact eq

theorem excess_required (hp : Physical s (t+1)) (hc : Canonical s (t+1+g))
    (hm : Both s t b) : g ∈ delays ∧ ∃ k, Excess g b k := by
  obtain ⟨hg,_,h₁,_,h₂⟩ := dominates hp hc (b:=b) ⟨hm.1.fits,hm.2.fits⟩
  obtain ⟨v,hs⟩ := hc.1
  obtain ⟨z,hz⟩ := split_actual hp hc hm hs
  obtain ⟨h₀,h₃⟩ := bill g hg
  exact ⟨hg,z.length,by rw [hz.count₀,h₀.1],by rw [hz.count₁,h₃.1],
    h₁,h₂,hz.clean.length_le_of_subset hz.room⟩

end LangtonsAnt.Onset.Cost
