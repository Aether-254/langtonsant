import DelayProof

/-! # Width transfer from the four independent checks -/
namespace LangtonsAnt.RankPorts.Delay

def Checked : Prop :=
  ∀ q s : Bool,
    (Query.mk 134 s q 3).verify 16 (start (if s then 36 else 30)) = true

theorem Checked.width (tab : Checked) {P : Nat} {w : Nat → Bool}
    (hp : P ≤ 134) (hc : ConsistentWord P w) (q : Bool)
    (hd : wordDrift P w = if q then (3,-1) else (3,1)) :
    ∃ B : Int, ∀ i, i < P →
      B ≤ tilt q (wordPos w i) ∧ tilt q (wordPos w i) ≤ B+32 := by
  have hv : wordDrift P w = vector q := by rw [hd]; cases q <;> rfl
  let u : Word := ⟨P,w,q,hc,hv,by omega⟩
  obtain ⟨v⟩ := u.has_window
  have hn := v.narrow (H := 134) (lt := 3) (lb := 3) (mt := 36) (mb := 30)
    hp (by decide) (by decide) (tab q true) (tab q false)
  have hs := v.span_cast
  refine ⟨v.bot,?_⟩
  intro i hi
  have hh := v.bounds i hi
  change v.bot ≤ u.label i ∧ u.label i ≤ v.bot + 32
  omega

end LangtonsAnt.RankPorts.Delay
