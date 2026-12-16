import BasinOctCycle

/-!
# Steady eight-rate consequences

M is the maximum absolute component of the period displacement.
For each initially black discovery class, only its projection on
the selected dominant axis matters. The extra charge is the size
of the twelve-column cyclic shadow, in addition to the previous
one-, three- and nine-column charges.
-/
namespace LangtonsAnt.Basin.Oct
open Screen Spray Ripple.Fibre

def clustered (m q f : Nat) := Screen.price m q f 2+min m (q+11*f)

variable {s : State} {P T K C : Nat} {v : Point}

theorem Checked.clusters (a : Checked) (h : HighwayFrom s T P v)
    (hp : 0<P) (hk : Grows (volume s) P K) :
    8*peak v≤K+clustered (peak v) (q s T P v) (f s T P v) := by
  have hn := mask_normal s T P v
  have hm := Int.natCast_nonneg (peak v)
  have hu := mask_distinct s T P v
  have hh := Nat.add_le_add (cost_le hn hm hu 2) (count hn hm 12)
  simp only [Int.natAbs_natCast,show 12-1=11 by rfl] at hh
  exact Nat.le_trans (a.exact_cost h hp hk) (Nat.add_le_add_left hh K)

theorem Checked.layer (a : Checked) (h : HighwayFrom s T P v)
    (hp : 0<P) (hk : Grows (volume s) P K) :
    8*peak v≤K+6*q s T P v+31*f s T P v := by
  have := a.clusters h hp hk
  unfold clustered Screen.price at this
  omega

theorem Checked.discovery (a : Checked) (h : HighwayFrom s T P v)
    (hp : 0<P) (hk : Grows (volume s) P K) (hc : Grows (initiallyBlack s) P C) :
    8*peak v≤K+37*C := by
  have := a.layer h hp hk
  have := q_gain h hp hc
  have := f_le s T P v
  omega

theorem Checked.rate (a : Checked) (hf : FiniteSupport s.board)
    (h : HighwayFrom s T P v) (hp : 0<P) (hk : Grows (volume s) P K) :
    8*peak v≤K := by
  have hh := a.discovery h hp hk (black_growth h hp)
  rw [finite_classes hf h hp] at hh
  simpa using hh

theorem Checked.classes (a : Checked) (hf : FiniteSupport s.board)
    (h : HighwayFrom s T P v) (hp : 0<P) :
    8*peak v≤(rankZeroReps P (readColor (run s T))).length :=
  a.rate hf h hp ((occupied h hp).mpr rfl)

theorem Checked.window (a : Checked) (hf : FiniteSupport s.board)
    (h : HighwayFrom s T P v) (hp : 0<P) :
    ∃ N, ∀ n, N≤n → volume s n+8*peak v≤volume s (n+P) := by
  obtain ⟨N,hN⟩ := (occupied h hp).mpr rfl
  have := a.classes hf h hp
  exact ⟨N,fun n hn => by rw [hN n hn];omega⟩

end LangtonsAnt.Basin.Oct
