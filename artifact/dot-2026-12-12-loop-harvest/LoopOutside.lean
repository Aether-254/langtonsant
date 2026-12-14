import LoopTicks
import HammingCorner

/-!
# Odd visits escaping in every quadrant

Even after matching the pose and a growing set of board probes, a
nonempty discrepancy remains in every closed quadrant of the pose.
Different quadrants can use the same site on a shared ray. The entire
discrepancy sets of nonconsecutive buffered blocks are disjoint.
-/

namespace LangtonsAnt.RangePower.Patch.Loop
open Occupation (count)
open Hamming (Quadrant quadrant_change)
noncomputable section

def Changed (s : State) (b : Nat → Nat) (k : Nat) (z : Point) : Prop :=
  (run s (b k)).board z ≠ (run s (b (k+1))).board z

variable {s : State} {p z : Point} {c L k j : Nat} {B b : Nat → Nat}
  {K : Nat → List Point} {q : Nat → Point}

theorem parity (s : State) (n : Nat) (z : Point) :
    s.board z = (run s n).board z ↔ visits s n z % 2 = 0 := by
  rw [visits,Mouth.visits_eq]
  induction n with
  | zero => exact iff_of_true rfl rfl
  | succ n ih =>
    rw [Mouth.tally_end,run_succ]
    by_cases hp : (run s n).pos=z
    · cases ha : s.board z <;> cases hb : (run s n).board z <;>
        simp [step,LangtonsAnt.flip,hp,ha,hb] at ih ⊢ <;> omega
    · simp only [step,LangtonsAnt.flip,hp,Ne.symm hp,↓reduceIte,Nat.add_zero]
      exact ih

theorem odd_iff (h : b k < b (k+1)) :
    Changed s b k z ↔ count s (b k) (b (k+1)-b k) z % 2 = 1 := by
  have he := parity (run s (b k)) (b (k+1)-b k) z
  rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt h)] at he
  unfold Changed
  change ¬((run s (b k)).board z = (run s (b (k+1))).board z) ↔ visits (run s (b k)) (b (k+1)-b k) z % 2 = 1
  rw [he]
  omega

theorem Chain.outside (h : Chain s p c L B K q b) (k : Nat) (r : Direction) :
    ∃ z, Quadrant r p z ∧ Changed s b k z ∧
      count s (b k) (b (k+1)-b k) z % 2 = 1 ∧ ∀ i ≤ k, z ∉ q i :: K i := by
  have hi := h.grows k
  have he : run (run s (b k)) (b (k+1)-b k) = run s (b (k+1)) := by
    rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt hi)]
  obtain ⟨z,hz,hc⟩ := quadrant_change (s:=run s (b k))
    (n:=b (k+1)-b k) (by omega) (by rw [he,h.back,h.back])
    (by rw [he,h.pose k]) r
  rw [he] at hc
  rw [h.back] at hz
  exact ⟨z,hz,hc,(odd_iff hi).mp hc,fun i hit hm => hc (h.stable k i hit z hm)⟩

theorem Changed.queried (h : Changed s b k z) (hi : b k < b (k+1)) :
    ∃ t, b k ≤ t ∧ t < b (k+1) ∧ (run s t).pos=z := by
  have hh := (odd_iff hi).mp h
  have hu : 0 < count s (b k) (b (k+1)-b k) z := by omega
  obtain ⟨i,hi'⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hu)
  obtain ⟨ht,hp⟩ := DiagonalStrip.mem_visitTimes.mp hi'
  exact ⟨b k+i,by omega,by omega,by rw [run_add];exact hp⟩

theorem LagOne.disjoint (hl : LagOne s b) (hg : ∀ k, b k < b (k+1))
    (hk : k+2 ≤ j) (hc : Changed s b k z) : ¬Changed s b j z := by
  obtain ⟨t,_,ht,rfl⟩ := hc.queried (hg k)
  cases j with
  | zero => omega
  | succ j =>
    have h₀ := clocks hg (show k+1 ≤ j by omega)
    exact fun he => he (hl j t (by omega))

theorem Chain.remote (h : Chain s p c L B K q b) (hl : LagOne s b)
    (k : Nat) (r : Direction) :
    ∃ z, Quadrant r p z ∧ count s (b (k+1)) (b (k+2)-b (k+1)) z % 2 = 1 ∧
      (∀ t < b k, (run s t).pos ≠ z) ∧ ∀ i ≤ k+1, z ∉ q i :: K i := by
  obtain ⟨z,hz,hc,ho,hh⟩ := h.outside (k+1) r
  refine ⟨z,hz,ho,?_,hh⟩
  intro t ht he
  exact hc (he ▸ hl k t ht)

end
end LangtonsAnt.RangePower.Patch.Loop
