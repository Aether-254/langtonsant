import FarProof

/-! # Width transfer from the four independent checks -/
namespace LangtonsAnt.RankPorts.Far
open Delay (Query start vector tilt)

def Checked : Prop :=
  ∀ q s : Bool,
    (Query.mk 134 s q 3).verify (if s then 16 else 18)
      (start (if q then (if s then 40 else 32) else 36)) = true

theorem Checked.width (tab : Checked) {P : Nat} {w : Nat → Bool}
    (hp : P ≤ 146) (hc : ConsistentWord P w) (q : Bool)
    (hd : wordDrift P w = if q then (3,-1) else (3,1)) :
    ∃ B : Int, ∀ i, i < P →
      B ≤ tilt q (wordPos w i) ∧ tilt q (wordPos w i) ≤ B+34 := by
  have hv : wordDrift P w = vector q := by rw [hd]; cases q <;> rfl
  let u : Word := ⟨P,w,q,hc,hv,by omega⟩
  obtain ⟨v⟩ := u.has_window
  have hn := v.narrow (H := 134) (lt := 3) (lb := 3)
    (mt := if q then 40 else 36) (mb := if q then 32 else 36)
    rfl (by have := u.cap; split <;> omega) (tab q true) (tab q false)
  have hs := v.span_cast
  refine ⟨v.bot,?_⟩
  intro i hi
  have hh := v.bounds i hi
  change v.bot ≤ u.label i ∧ u.label i ≤ v.bot + 34
  omega

end LangtonsAnt.RankPorts.Far
