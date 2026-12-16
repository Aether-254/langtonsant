import BasinChannelPulse

/-!
# One exact memory bit

The bit is true exactly when the exceptional western point has
already been visited, strictly before the given time. It is initially
false and cannot change while the trajectory is east of the cut.
-/
namespace LangtonsAnt.Basin.Cape.Channel
open Grid Cone Spray

def PointAt (s : State) (q : Bool) (X y : Int) (i : Nat) : Prop :=
  (run s i).pos=(X-1,sign q (y+3))

def Status (s : State) (q : Bool) (X y : Int) (t : Nat) (b : Bool) : Prop :=
  b=true ↔ ∃ i, i<t ∧ PointAt s q X y i

def Struck (s : State) (q : Bool) (X y : Int) (t j : Nat) : Prop :=
  ∃ i, t≤i ∧ i<j ∧ PointAt s q X y i

variable {s : State} {q b : Bool} {X y : Int} {t j : Nat}

theorem first_status (u : Bounce s q X y) (hf : First s X t) :
    Status s q X y t false := by
  refine ⟨fun h => False.elim (Bool.noConfusion h),?_⟩
  rintro ⟨i,hi,hp⟩
  obtain ⟨k,hk,h₀,_⟩ := u i hp
  have := hf.2 k (by split at hk <;> omega)
  rw [h₀] at this
  exact False.elim (Int.lt_irrefl _ this)

theorem Status.untouched (h : Status s q X y t b) (h₀ : t≤j)
    (hu : ¬Struck s q X y t j) : Status s q X y j b := by
  constructor
  · intro hb
    obtain ⟨i,hi,hp⟩ := h.mp hb
    exact ⟨i,by omega,hp⟩
  rintro ⟨i,hi,hp⟩
  exact h.mpr ⟨i,Nat.lt_of_not_ge fun hg => hu ⟨i,hg,hi,hp⟩,hp⟩

theorem Status.right (h : Status s q X y t b) (h₀ : t≤j)
    (hw : ∀ i, t≤i → i<j → X≤(run s i).pos.1) : Status s q X y j b := by
  apply h.untouched h₀
  rintro ⟨i,hi,hj,hp⟩
  have := hw i hi hj
  rw [PointAt] at hp
  rw [hp] at this
  dsimp at this
  omega

theorem Status.spent (h : Status s q X y t b) (e : Single s q X y)
    (hu : Struck s q X y t j) : b=false ∧ Status s q X y j true := by
  obtain ⟨i,hi,hj,hp⟩ := hu
  refine ⟨?_,⟨fun _ => ⟨i,hj,hp⟩,fun _ => rfl⟩⟩
  cases b
  · rfl
  obtain ⟨n,hn,hp'⟩ := h.mp rfl
  have := e.single n i hp' hp
  omega

theorem Trip.pair (h : Trip s X t j) (u : Bounce s q X y)
    (hit : Struck s q X y t j) :
    j=t+2 ∧ level s (base 9 q y) t=(if q then 5 else 3) ∧
      level s (base 9 q y) j=(if q then 6 else 4) := by
  obtain ⟨i,hi,hj,hp⟩ := hit
  obtain ⟨k,hk,h₀,h₁,h₂,h₃,_⟩ := u i hp
  have hlo : k<i ∧ i≤k+2 := by split at hk <;> omega
  have ht : k<t := by
    apply Nat.lt_of_not_ge
    intro hg
    have := h.west k hg (by omega)
    rw [h₀] at this
    exact Int.lt_irrefl _ this
  have he : t=k+1 := by
    by_cases ha : t=k+2
    · have := h.out.came
      rw [ha,show k+2-1=k+1 by omega,h₁,Prod.mk.injEq] at this
      omega
    omega
  have hm : j=k+3 := by
    have hl : k+2<j := by
      by_cases hn : j=k+2
      · have := h.back.here
        rw [hn,h₂] at this
        dsimp at this
        omega
      omega
    apply Nat.le_antisymm _ (by omega)
    apply Nat.le_of_not_gt
    intro hg
    have := h.west (k+3) (by omega) hg
    rw [h₃] at this
    exact Int.lt_irrefl _ this
  refine ⟨by omega,?_⟩
  rw [he,hm,level,level,h₁,h₃]
  cases q <;> simp [base,sign] <;> omega

end LangtonsAnt.Basin.Cape.Channel
