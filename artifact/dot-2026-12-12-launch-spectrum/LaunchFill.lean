import LaunchSplit

/-!
# Every allowed number of extra marks is achievable

Any subset of the off-path slots may be appended, independently of
the requested launch time. No other freedom remains in the two
boards after fixing the orientation and origin.
-/
namespace LangtonsAnt.Onset.Cost

def decorated (i : Nat) (e : List Point) : State :=
  {crop i with board := fun p => decide (p ∈ front i ++ e)}

theorem decorated_finite (i : Nat) (e : List Point) :
    FiniteSupport (decorated i e).board :=
  ⟨front i ++ e,fun _ h => of_decide_eq_true h⟩

variable {i t g k : Nat} {b : Caps} {e : List Point}

theorem decorated_lock (hi : i<104) (hd : ∀ p ∈ e, ¬ Active i p) :
    Lock i (decorated i e) (kink (run guide i)) := by
  refine ⟨rfl,rfl,?_⟩
  intro p hp
  have hn : p ∉ e := fun h => hd p h hp
  change decide (p ∈ front i ++ e)=(kink (run guide i)).board p
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff,List.mem_append,front_exact hi]
  simp only [hp,hn,true_and,or_false]

theorem decorated_post (hi : i<104) (hd : ∀ p ∈ e, ¬ Active i p) (p : Point) :
    p ∈ mask i ++ e ↔ (step (decorated i e)).board p=true := by
  rw [List.mem_append]
  change _ ↔ flip (fun q => decide (q ∈ front i ++ e)) (run guide i).pos p=true
  by_cases h : p=(run guide i).pos
  · have hn : p ∉ e := fun he => hd p he ⟨0,h.symm⟩
    have hc := (crop_post hi p).symm
    change _ ↔ flip (fun q => decide (q ∈ front i)) (run guide i).pos p=true at hc
    rw [h] at hn hc ⊢
    simp only [flip_same,List.mem_append,hn,or_false] at hc ⊢
    exact hc
  · rw [flip_other _ h,decide_eq_true_iff,List.mem_append,front,paint_mem,
      ← dial_eq hi,ite_eq_right h]

theorem decorate (t : Nat) (hg : g ∈ delays) (hb : Excess g b e.length)
    (he : e.Nodup) (hs : e ⊆ slots (103-g) b.r₀ b.r₁) :
    ∃ s : State, FiniteSupport s.board ∧ run s t=decorated (103-g) e ∧
      Physical s (t+1) ∧ Canonical s (t+1+g) ∧ Both s t b := by
  let i := 103-g
  obtain ⟨g₀,g₁⟩ := range_check _ hg
  have hi : i<104 := by unfold i;omega
  have hi' : i+1<104 := by unfold i;omega
  have hg' : 103-i=g := by unfold i;omega
  have hl : Last guide i := (last_iff hi).mpr (by rwa [hg'])
  have hz : ∀ p ∈ e, Near (dial i) p b.r₀ ∧ Near (dial (i+1)) p b.r₁ ∧ ¬ Active i p :=
    fun p hp => (slots_mem _ _ _ _).mp (hs hp)
  have hd : ∀ p ∈ e, ¬ Active i p := fun p h => (hz p h).2.2
  obtain ⟨s,hf,h⟩ := rewind _ (decorated_finite i e) t
  have ha : Lock i (run s t) (kink (run guide i)) := by
    rw [h]
    exact decorated_lock hi hd
  obtain ⟨hp,hc⟩ := lock_onsets ha hi hl
  rw [hg'] at hc
  obtain ⟨m₀,m₁,r₀,r₁,_⟩ := hb
  have hr : Allows i b := (allowances hg b).mpr
    ⟨by omega,r₀,by omega,r₁⟩
  obtain ⟨a,c⟩ := bill g hg
  have hx : (front i).length=(tariff g).m₀ := a.1
  have hy : (mask i).length=(tariff g).m₁ := c.1
  have fx : ∀ p ∈ front i, Active i p := fun p h => ((front_exact hi p).mp h).1
  have fy : ∀ p ∈ mask i, Active i p := fun p h => ((mask_exact hi p).mp h).1
  refine ⟨s,hf,h,hp,hc,?_,?_⟩
  · rw [h]
    refine ⟨front i ++ e,attach (paint_nodup (unroll_clean _) _ _) fx he hd,
      by rw [List.length_append,hx,m₀],fun _ => decide_eq_true_iff.symm,?_⟩
    change ∀ p ∈ front i ++ e, Near (run guide i).pos p _
    rw [dial_eq hi]
    intro p hq
    rcases List.mem_append.mp hq with ha'|he'
    · exact hr.1.2 p ha'
    · exact (hz p he').1
  · refine ⟨mask i ++ e,attach (unroll_clean _) fy he hd,
      by rw [List.length_append,hy,m₁],?_,?_⟩
    · rw [run_succ,h]
      exact decorated_post hi hd
    · have h' : (run s (t+1)).pos=(run guide (i+1)).pos := (locked_trace ha hl 0).1
      rw [h',dial_eq hi']
      intro p hq
      rcases List.mem_append.mp hq with ha'|he'
      · exact hr.2.2 p ha'
      · exact (hz p he').2.1

theorem excess_suffices (t : Nat) (hg : g ∈ delays) (hb : Excess g b k) :
    Realized t g b := by
  let z := slots (103-g) b.r₀ b.r₁
  have hk : k≤z.length := hb.2.2.2.2
  have hn : (z.take k).length=k := by rw [List.length_take,Nat.min_eq_left hk]
  have hd : z.Nodup := slots_nodup _ _ _
  obtain ⟨s,hf,_,h⟩ := decorate (e:=z.take k) (b:=b) t hg (by rwa [hn])
    (hd.sublist (List.take_sublist k _)) (fun _ h => List.mem_of_mem_take h)
  exact ⟨s,hf,h⟩

theorem spectrum (t g : Nat) (b : Caps) :
    Realized t g b ↔ g ∈ delays ∧ ∃ k, Excess g b k := by
  constructor
  · rintro ⟨_,_,hp,hc,hm⟩
    exact excess_required hp hc hm
  · rintro ⟨hg,k,h⟩
    exact excess_suffices t hg h

def check (g : Nat) (b : Caps) : Bool :=
  if g ∈ delays then decide (Excess g b (b.m₀-(tariff g).m₀)) else false

theorem check_iff (t g : Nat) (b : Caps) :
    check g b=true ↔ Realized t g b := by
  rw [spectrum]
  by_cases hg : g ∈ delays
  · rw [check,ite_eq_left hg,and_iff_right hg]
    rw [decide_eq_true_iff]
    constructor
    · exact fun h => ⟨_,h⟩
    · rintro ⟨k,h⟩
      rw [show b.m₀-(tariff g).m₀=k by have := h.1;omega]
      exact h
  · simp [check,hg]

end LangtonsAnt.Onset.Cost
