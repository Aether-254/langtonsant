import DelayBridge
import ElevenWord

/-! # Closing the oblique case with the eleven-launch exclusion -/
namespace LangtonsAnt.RankPorts.Delay

theorem Checked.no_three_one (tab : Checked) (le : Oblique.Eleven.Checked)
    {P : Nat} {w : Nat → Bool} (hp : P ≤ 134) (hc : ConsistentWord P w) (q : Bool)
    (hd : wordDrift P w = if q then (3,-1) else (3,1)) : False := by
  obtain ⟨B,hB⟩ := tab.width hp hc q hd
  apply le.word_no_short hc q hd (by omega) B
  intro i hi
  have h := hB i hi
  have he : Oblique.Eleven.tilt q (wordPos w i) = tilt q (wordPos w i) := by
    cases q <;> simp [Oblique.Eleven.tilt,tilt,alt] <;> omega
  rw [he]
  exact h

end LangtonsAnt.RankPorts.Delay
