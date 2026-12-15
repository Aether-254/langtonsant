import GapPrice

/-!
# Surplus and a compensating gap

At any positive rational threshold, surviving all prefix tests
up to an explicit horizon forces a logarithmic positive excess,
followed immediately by a matching block of misses.
-/

namespace LangtonsAnt.RangePower.Root.Shift

def horizon (c L w : Nat) := L*price w/c+1

def Swing (s : State) (p : Point) (c L w : Nat) :=
  ∃ i, 0<i ∧ i+(2*w+1)≤horizon c L w ∧
    c*i+c*(2*w+1) ≤ L*visits s i p ∧ visits (run s i) (2*w+1) p=0

variable {s : State} {p : Point} {c L w n : Nat}

theorem crowded (hc : 0<c) (h : Through s p c L (horizon c L w)) : price w < visits s (horizon c L w) p := by
  have ht := h _ (Nat.le_refl _)
  have hu : L*price w < c*horizon c L w := by
    rw [Nat.mul_comm c]
    exact (Nat.div_lt_iff_lt_mul hc).mp (Nat.lt_succ_self _)
  exact Nat.lt_of_not_ge (fun he => by have := Nat.mul_le_mul_left L he;omega)

theorem swing (hc : 0<c) (h : Through s p c L (horizon c L w)) : Swing s p c L w := by
  obtain ⟨i,hi,hz⟩ := empty_interval (crowded hc h)
  have ht := h _ hi
  rw [Nat.mul_add,split,hz,Nat.add_zero] at ht
  refine ⟨i,?_,hi,ht,hz⟩
  have hp : 0 < c*(2*w+1) := Nat.mul_pos hc (Nat.succ_pos _)
  apply Nat.lt_of_not_ge
  intro hh
  rw [show i=0 by omega,show visits s 0 p=0 by rfl,Nat.mul_zero,Nat.mul_zero] at ht
  omega

theorem late (hc : 0<c) (hn : ¬Gap s p c L) (w U : Nat) :
    ∃ T ≥ U, Through (run s T) p c L (horizon c L w) ∧ Swing (run s T) p c L w := by
  apply Classical.byContradiction
  intro he
  apply hn
  refine gap_of_test (M:=horizon c L w) (U:=U) (Nat.succ_pos _) ?_
  intro T hT ht
  exact he ⟨T,hT,ht,swing hc ht⟩

theorem canonical (hc : 0<c) (hn : ¬UniformGap c L) (w : Nat) :
    ∃ s, Canonical s ∧ FiniteSupport s.board ∧
      Through s O c L (horizon c L w) ∧ Swing s O c L w := by
  apply Classical.byContradiction
  intro he
  apply hn
  refine (uniform_iff_test hc).mpr ⟨horizon c L w,Nat.succ_pos _,?_⟩
  intro s hs hf ht
  exact he ⟨s,hs,hf,ht,swing hc ht⟩

end LangtonsAnt.RangePower.Root.Shift
