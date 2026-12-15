import LaunchPose

/-!
# Simultaneously tight witnesses by deleting unused ink

On every allowed positive-delay phase, both masks are forced. Their
costs are attained simultaneously at any prescribed positive launch
time. The proof removes all sites outside the live query set before
rewinding the resulting state.
-/
namespace LangtonsAnt.Onset.Cost

def front (i : Nat) := paint (mask i) (dial i) (!certifiedColor i)

theorem front_exact {i : Nat} (hi : i<104) (p : Point) :
    p ∈ front i ↔ Active i p ∧ (kink (run guide i)).board p=true := by
  rw [front,paint_mem,← dial_eq hi,← highwaySeed_exact_reads]
  by_cases h : p=(run guide i).pos
  · rw [ite_eq_left h,h]
    simp only [kink,flip_same]
    exact ⟨fun e => ⟨⟨0,rfl⟩,e⟩,And.right⟩
  · rw [ite_eq_right h,mask_exact hi]
    simp only [kink,flip_other _ h]

def crop (i : Nat) : State :=
  {kink (run guide i) with board := fun p => decide (p ∈ front i)}

theorem crop_finite (i : Nat) : FiniteSupport (crop i).board :=
  ⟨front i,fun _ h => of_decide_eq_true h⟩

theorem crop_post {i : Nat} (hi : i<104) (p : Point) :
    (step (crop i)).board p=true ↔ p ∈ mask i := by
  by_cases h : p=(run guide i).pos
  · subst p
    have ha : Active i (run guide i).pos := ⟨0,rfl⟩
    change flip (crop i).board (run guide i).pos (run guide i).pos=true ↔ _
    rw [flip_same,mask_exact hi]
    change (!(decide ((run guide i).pos ∈ front i)))=true ↔ _
    simp only [front_exact hi,ha,kink,
      flip_same,true_and]
    cases (run guide i).board (run guide i).pos <;> decide
  · change flip (crop i).board (run guide i).pos p=true ↔ _
    rw [flip_other _ h]
    change decide (p ∈ front i)=true ↔ _
    rw [decide_eq_true_iff,front,paint_mem,← dial_eq hi,ite_eq_right h]

structure Lock (i : Nat) (s r : State) : Prop where
  pos : s.pos=r.pos
  dir : s.dir=r.dir
  bits : ∀ p, Active i p → s.board p=r.board p

theorem advance {s r : State} {i : Nat} (h : Lock i s r) (ha : Active i r.pos) :
    Lock i (step s) (step r) := by
  obtain ⟨hp,hd,hb⟩ := h
  have hc := hb _ ha
  constructor
  · simp only [step,hp,hd,hc]
  · simp only [step,hp,hd,hc]
  · intro p hn
    simp [step,hp,flip,hb _ hn]

theorem crop_lock {i : Nat} (hi : i<104) :
    Lock i (crop i) (kink (run guide i)) := by
  refine ⟨rfl,rfl,?_⟩
  intro p hp
  change decide (p ∈ front i)=(kink (run guide i)).board p
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff,front_exact hi]
  exact ⟨And.right,fun h => ⟨hp,h⟩⟩

theorem continue_lock {s : State} {i : Nat} (h : Lock i s (kink (run guide i)))
    (hl : Last guide i) (k : Nat) :
    Lock i (run s k) (run (kink (run guide i)) k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    apply advance ih
    have hh : Last (run guide i) 0 := by
      intro j hj
      rw [← run_add,← run_add]
      exact hl _ (by omega)
    rw [(kink_last hh k).1,← run_add]
    exact ⟨k,rfl⟩

variable {s : State} {t i : Nat}

theorem locked_trace (h : Lock i (run s t) (kink (run guide i)))
    (hl : Last guide i) (j : Nat) :
    (run s (t+1+j)).pos=(run guide (i+1+j)).pos ∧
    (run s (t+1+j)).dir=(run guide (i+1+j)).dir ∧
    readColor s (t+1+j)=readColor guide (i+1+j) := by
  let r := kink (run guide i)
  have hh : run r 0=kink (run guide i) := rfl
  have a := alignment hh hl j
  have h' : Lock i (run s (t+1+j)) (run r (0+1+j)) := by
    rw [Nat.add_assoc,run_add s t,Nat.zero_add]
    exact continue_lock h hl _
  refine ⟨h'.pos.trans a.pos,h'.dir.trans a.dir,?_⟩
  have ha : Active i (run r (0+1+j)).pos := by
    rw [a.pos]
    exact ⟨1+j,by rw [← Nat.add_assoc]⟩
  rw [← alignment_read hh hl]
  unfold readColor
  rw [h'.pos,h'.bits _ ha]

theorem lock_onsets (h : Lock i (run s t) (kink (run guide i)))
    (hi : i<104) (hl : Last guide i) :
    Physical s (t+1) ∧ Canonical s (t+1+(103-i)) := by
  have hw : HighwayFrom s (t+1) 104 (-2,-2) := by
    intro j hj
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
    have a := locked_trace h hl k
    have b := locked_trace h hl (k+104)
    rw [Nat.add_assoc (t+1) k 104,b.1,b.2.1,a.1,a.2.1,← Nat.add_assoc (i+1) k 104]
    exact guide_highway _ (Nat.zero_le _)
  have hp : Physical s (t+1) := by
    apply physical_earliest hw (by decide)
    rw [show t+104=t+1+103 by omega,(locked_trace h hl 103).2.1,
      show i+1+103=i+104 by omega,(guide_highway i (Nat.zero_le _)).2,h.dir]
    exact opposite_ne _
  refine ⟨hp,canonical_earliest hp (v:=(-2,-2))
    ⟨fun j hj => hw j (by omega),?_⟩ (by omega)⟩
  intro j
  rw [Nat.add_assoc (t+1),(locked_trace h hl _).2.2,
    show i+1+(103-i+j)=104+j by omega,guide_next]

structure Caps where
  m₀ : Nat
  r₀ : Nat
  m₁ : Nat
  r₁ : Nat

def Meets (s : State) (t : Nat) (b : Caps) :=
  Fits (run s t) b.m₀ b.r₀ ∧ Fits (run s (t+1)) b.m₁ b.r₁

def Achieved (t g : Nat) (b : Caps) :=
  ∃ s : State, FiniteSupport s.board ∧ Physical s (t+1) ∧ Canonical s (t+1+g) ∧ Meets s t b

def Allows (i : Nat) (b : Caps) :=
  Within (front i) (dial i) b.m₀ b.r₀ ∧ Within (mask i) (dial (i+1)) b.m₁ b.r₁

theorem forced {g : Nat} {b : Caps} (hp : Physical s (t+1)) (hc : Canonical s (t+1+g))
    (hm : Meets s t b) : g ∈ delays ∧ Allows (103-g) b := by
  obtain ⟨hg,h₀,h₁⟩ := any_gap hp hc (by omega)
  rw [show t+1+g-(t+1)=g by omega] at hg
  obtain ⟨v,hs⟩ := hc.1
  let i := 103-g
  have he : t+104-(t+1+g)=i := by unfold i;omega
  have hi : i+1<104 := by unfold i;omega
  have hi' : i<104 := by omega
  have hx := position hp hc hs 0
  have hy := position hp hc hs 1
  simp only [he,Nat.add_zero,dial_eq hi'] at hx
  rw [he,dial_eq hi] at hy
  refine ⟨hg,fit_lower (chart_iso _ _ _) hx (paint_nodup (unroll_clean _) _ _) ?_ hm.1,
    fit_lower (chart_iso _ _ _) hy (unroll_clean _) ?_ hm.2⟩
  · intro p h
    obtain ⟨ha,hb⟩ := (front_exact hi' p).mp h
    rw [← he] at ha hb
    exact (before_agreement hp hc hs ha).trans hb
  · intro p h
    obtain ⟨ha,hb⟩ := (mask_exact hi' p).mp h
    rw [← he] at ha hb
    exact (active_agreement hp hc hs ha).trans hb

theorem build {g : Nat} {b : Caps} (t : Nat) (hg : g ∈ delays) (hb : Allows (103-g) b) :
    Achieved t g b := by
  obtain ⟨h₀,h₁⟩ := range_check _ hg
  let i := 103-g
  have hi : i<104 := by unfold i;omega
  have hi' : i+1<104 := by unfold i;omega
  have he : 103-i=g := by unfold i;omega
  have hl : Last guide i := (last_iff hi).mpr (by rwa [he])
  obtain ⟨s,hs,h⟩ := rewind (crop i) (crop_finite i) t
  have ha : Lock i (run s t) (kink (run guide i)) := by rw [h];exact crop_lock hi
  obtain ⟨hp,hc⟩ := lock_onsets ha hi hl
  rw [he] at hc
  refine ⟨s,hs,hp,hc,?_,?_⟩
  · rw [h]
    refine ⟨front i,?_,fun _ e => of_decide_eq_true e⟩
    change Within _ (run guide i).pos _ _
    rw [dial_eq hi]
    exact hb.1
  · refine ⟨mask i,?_,?_⟩
    · have a : (run s (t+1)).pos=(run guide (i+1)).pos := (locked_trace ha hl 0).1
      rw [a,dial_eq hi']
      exact hb.2
    · intro p hq
      rw [run_succ,h] at hq
      exact (crop_post hi p).mp hq

theorem possible (t g : Nat) (b : Caps) :
    Achieved t g b ↔ g ∈ delays ∧ Allows (103-g) b := by
  constructor
  · rintro ⟨_,_,hp,hc,hm⟩
    exact forced hp hc hm
  · exact fun h => build t h.1 h.2

end LangtonsAnt.Onset.Cost
