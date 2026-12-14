import SiteInk

/-!
# Rational lower bounds uniform over the choice of both arms
-/

namespace LangtonsAnt.Mouth.Pocket.Ten
open Track (seen seen_mem seen_nodup)

variable {s : State} {a b m n : Nat}

theorem range_mono (s : State) (h : m≤n) : rangeSize s m≤rangeSize s n := by
  apply (seen_nodup (trace s) m).length_le_of_subset
  intro p hp
  obtain ⟨i,hi,he⟩ := seen_mem.mp hp
  exact seen_mem.mpr ⟨i,by omega,he⟩

/-- This needs no finite initial support. -/
theorem range_grows (s : State) (K : Nat) : ∃ n, K≤rangeSize s n := by
  induction K with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ K ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨i,hi⟩ := escapes_finite_set s (seen (trace s) n)
    have hd : (trace s i :: seen (trace s) n).Nodup :=
      List.nodup_cons.mpr ⟨hi,seen_nodup _ _⟩
    have hs : trace s i :: seen (trace s) n ⊆ seen (trace s) (n+i+1) := by
      intro p hp
      rcases List.mem_cons.mp hp with h|h
      · exact seen_mem.mpr ⟨i,by omega,h.symm⟩
      · obtain ⟨j,hj,he⟩ := seen_mem.mp h
        exact seen_mem.mpr ⟨j,by omega,he⟩
    exact ⟨n+i+1,Nat.le_trans (Nat.succ_le_succ hn) (hd.length_le_of_subset hs)⟩

theorem leakage_grows (hf : FiniteSupport s.board) (K : Nat) :
    ∃ N, ∀ n≥N, ∀ X Y : Int, K<leakage X Y s n := by
  obtain ⟨ink,hs⟩ := hf
  obtain ⟨N,hN⟩ := range_grows s (201*K+200*ink.length+6041)
  refine ⟨N,?_⟩
  intro n hn X Y
  have := range_mono s hn
  have := range_bound hs X Y n
  omega

private theorem ratio {Q : Int → Int → Nat → Nat} {C : Nat}
    (hb : ∀ X Y n, rangeSize s n ≤ 201*Q X Y n+C) (h : 201*a<b) :
    ∃ N, ∀ n≥N, ∀ X Y : Int, a*rangeSize s n ≤ b*Q X Y n := by
  obtain ⟨N,hN⟩ := range_grows s (201*(a*C)+C)
  refine ⟨N,?_⟩
  intro n hn X Y
  have hs := Nat.le_trans hN (range_mono s hn)
  have hi : a*C≤Q X Y n := by have := hb X Y n;omega
  calc
    _ ≤ a*(201*Q X Y n+C) := Nat.mul_le_mul_left _ (hb X Y n)
    _ = 201*a*Q X Y n+a*C := by rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm a 201]
    _ ≤ 201*a*Q X Y n+Q X Y n := Nat.add_le_add_left hi _
    _ = (201*a+1)*Q X Y n := by rw [Nat.succ_mul (201*a)]
    _ ≤ _ := Nat.mul_le_mul_right _ h

/-- For arbitrary boards count exterior sites and initially black
single-arm sites together. These two sets are disjoint. -/
theorem robust_density (s : State) (h : 201*a<b) :
    ∃ N, ∀ n≥N, ∀ X Y : Int,
      a*rangeSize s n ≤ b*(leakage X Y s n+armInk X Y s n) := by
  apply ratio (C:=6040) (Q:=fun X Y n => leakage X Y s n+armInk X Y s n) _ h
  intro X Y n
  have := local_bound s X Y n
  omega

/-- For every rational a/b strictly below 1/201 the corresponding
lower bound eventually holds even for the worst placement of the cross.
The hypothesis only controls queried ink, not the rest of the board. -/
theorem density_of_bounded_ink {M : Nat}
    (hi : ∀ X Y n, armInk X Y s n≤M) (h : 201*a<b) :
    ∃ N, ∀ n≥N, ∀ X Y : Int, a*rangeSize s n ≤ b*leakage X Y s n := by
  apply ratio (C:=200*M+6040) (Q:=fun X Y n => leakage X Y s n) _ h
  intro X Y n
  rw [← Nat.add_assoc]
  exact Nat.le_trans (local_bound s X Y n)
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 200 (hi X Y n)) _) _)

theorem support_density (hf : FiniteSupport s.board) (h : 201*a<b) :
    ∃ N, ∀ n≥N, ∀ X Y : Int, a*rangeSize s n ≤ b*leakage X Y s n := by
  obtain ⟨ink,hs⟩ := hf
  exact density_of_bounded_ink (armInk_le hs) h

end LangtonsAnt.Mouth.Pocket.Ten
