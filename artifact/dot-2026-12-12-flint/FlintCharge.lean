import FlintCount

/-!
# Directional charges on the odd rows

A five-hit row has at most one unmatched white and sends at most one
unit towards the corresponding seam. A row with at least six hits can
send two units each way. A four-hit row sends nothing. Its two neighbors
supply at least two units in total: either both face charges are positive
or the open end estimate forces six hits on the other side.
-/

namespace LangtonsAnt.OddTransit.Flint
open TwoCellDiagonal Wall Light
variable {P : Nat} {r : Nat → Bool} {t : Int}

noncomputable def coin (P : Nat) (r : Nat → Bool) (t : Int) (b : Bool) : Nat := by
  classical
  exact if 6 ≤ visits P r t then 2 else if FourLabel P r t b then 0 else 1

theorem at_most (P : Nat) (r : Nat → Bool) (t : Int) (b : Bool) :
    coin P r t b ≤ 2 := by
  unfold coin
  split
  · decide
  · split <;> decide

theorem at_least_six (hv : 6 ≤ visits P r t) (b : Bool) :
    coin P r t b = 2 := by
  simp [coin,hv]

theorem five_or_less (hv : visits P r t ≤ 5) (b : Bool) :
    coin P r t b ≤ 1 := by
  unfold coin
  split
  · omega
  · split <;> decide

theorem none_iff (hv : visits P r t ≤ 5) (b : Bool) :
    coin P r t b = 0 ↔ FourLabel P r t b := by
  simp [coin,show ¬6 ≤ visits P r t by omega]

theorem thin_coins (z : Row P r t) (hv : visits P r t ≤ 4) (b : Bool) :
    coin P r t b = 0 :=
  (none_iff (by omega) b).mpr ⟨z.face b⟩

theorem spare (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hl : botLayer P r < t) (hu : t < topLayer P r) (ho : t%2=1)
    (hv : 5 ≤ visits P r t) :
    14 + coin P r t true + coin P r t false ≤ 3*visits P r t := by
  by_cases h₆ : 6 ≤ visits P r t
  · rw [at_least_six h₆,at_least_six h₆]
    omega
  obtain ⟨b,hb⟩ := face_of_five h hz hl hu ho (show visits P r t ≤ 5 by omega)
  have he := (none_iff (P:=P) (r:=r) (t:=t) (by omega) b).mpr hb
  have h₁ := five_or_less (P:=P) (r:=r) (t:=t) (by omega) true
  have h₂ := five_or_less (P:=P) (r:=r) (t:=t) (by omega) false
  cases b <;> omega

theorem supply (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1) (hl : botLayer P r < t-2) (hu : t+2 < topLayer P r)
    (ho : t%2=1) (z : Row P r t) :
    2 ≤ coin P r (t-2) true + coin P r (t+2) false := by
  by_cases ha : 6 ≤ visits P r (t-2)
  · rw [at_least_six ha]; omega
  by_cases hb : 6 ≤ visits P r (t+2)
  · rw [at_least_six hb]; omega
  have h₁ : coin P r (t-2) true ≠ 0 := by
    intro e
    obtain ⟨L⟩ := (none_iff (by omega) true).mp e
    have U : Row P r (t-2+2) := (show t=t-2+2 by omega) ▸ z
    obtain ⟨A⟩ := bare_below h hz hk (by omega) L U
    apply hb
    have he : neighbor (t-2+2) (!false) = t+2 := by simp [neighbor]
    have := A.six_next hk (by rw [he];omega) (by rw [he];omega)
    rw [he] at this;exact this
  have h₂ : coin P r (t+2) false ≠ 0 := by
    intro e
    obtain ⟨U⟩ := (none_iff (by omega) false).mp e
    obtain ⟨A⟩ := bare_above h hz hk ho z U
    apply ha
    exact A.six_next hk hl (show t-2 < topLayer P r by omega)
  omega

theorem local_charge (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1) (hl : botLayer P r < t-2) (hu : t+2 < topLayer P r)
    (ho : t%2=1) :
    14 + coin P r t true + coin P r t false ≤
      3*visits P r t + coin P r (t-2) true + coin P r (t+2) false := by
  by_cases hv : 5 ≤ visits P r t
  · have := spare h hz (by omega) (by omega) ho hv
    omega
  have h₄ : 4 ≤ visits P r t := four h hz (by omega) (by omega) ho
  obtain ⟨z⟩ := extract h hz (by omega) (by omega) ho (show visits P r t ≤ 4 by omega)
  have h₁ := thin_coins z (by omega) true
  have h₂ := thin_coins z (by omega) false
  have := supply h hz hk hl hu ho z
  omega

end LangtonsAnt.OddTransit.Flint
