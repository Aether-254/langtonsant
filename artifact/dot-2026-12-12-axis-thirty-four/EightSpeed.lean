import EightTransfer
import DiagonalStripPeriodicity
import PeriodicWordRealization
import Symmetry

/-!
# An unconditional L-infinity speed bound

For finite initial support the horizontal-piece argument applies after
each of the four rotations. The bound does not assume a translating
tail, a strip, or even a preferred direction of escape.
-/

namespace LangtonsAnt.FreshPieces.Eight

variable {s : State} {T P : Nat} {v : Point}

theorem east_bound (hf : FiniteSupport s.board) :
    ∃ C : Nat, ∀ N, 34*(run s N).pos.1 ≤ (N:Int)+C := by
  obtain ⟨X,hx,hw⟩ := DiagonalStrip.fresh_east_cut hf
  exact ⟨(34*X+183).toNat,fun N => by have := fresh_rate hx hw N; omega⟩

theorem finite_bound (hf : FiniteSupport s.board) :
    ∃ C : Nat, ∀ N, 34*max (run s N).pos.1.natAbs (run s N).pos.2.natAbs ≤ N+C := by
  obtain ⟨a,ha⟩ := east_bound hf
  obtain ⟨b,hb⟩ := east_bound (finiteSupport_rotate hf .south)
  obtain ⟨c,hc⟩ := east_bound (finiteSupport_rotate hf .east)
  obtain ⟨d,hd⟩ := east_bound (finiteSupport_rotate hf .west)
  refine ⟨max (max a b) (max c d),?_⟩
  intro N
  specialize ha N
  specialize hb N
  specialize hc N
  specialize hd N
  rw [rotate_run] at hb hc hd
  simp only [rotateState,rotatePoint] at hb hc hd
  omega

theorem period_east (hf : FiniteSupport s.board) (h : HighwayFrom s T P v) :
    34*v.1 ≤ P := by
  obtain ⟨C,hC⟩ := east_bound hf
  have blocks (k : Nat) : (run s (T+P*k)).pos.1 = (run s T).pos.1+(k:Int)*v.1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,(h _ (by omega)).1]
      change (run s (T+P*k)).pos.1 + v.1 = _
      rw [ih,Int.natCast_succ,Int.add_mul,Int.one_mul]
      omega
  apply Classical.byContradiction
  intro htoo
  let k := ((T:Int)+C-34*(run s T).pos.1).toNat+1
  have hn := Int.mul_le_mul_of_nonneg_left
    (show (P:Int)+1 ≤ 34*v.1 by omega) (show (0:Int) ≤ (k:Int) by omega)
  rw [Int.mul_add,Int.mul_one,Int.mul_comm (k:Int) (P:Int),
    ←Int.mul_assoc,Int.mul_comm (k:Int) 34,Int.mul_assoc] at hn
  specialize hC (T+P*k)
  rw [Int.natCast_add,Int.natCast_mul,blocks] at hC
  dsimp only [k] at *
  omega

end LangtonsAnt.FreshPieces.Eight

namespace LangtonsAnt

theorem HighwayFrom.thirty_four_mul_linf {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hf : FiniteSupport s.board) :
    34*max v.1.natAbs v.2.natAbs ≤ P := by
  have ha := FreshPieces.Eight.period_east hf h
  have hb := FreshPieces.Eight.period_east (finiteSupport_rotate hf .south) (h.rotate .south)
  have hc := FreshPieces.Eight.period_east (finiteSupport_rotate hf .east) (h.rotate .east)
  have hd := FreshPieces.Eight.period_east (finiteSupport_rotate hf .west) (h.rotate .west)
  simp only [rotatePoint] at hb hc hd
  omega

theorem ConsistentWord.thirty_four_mul_linf {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) :
    34*max (wordDrift P w).1.natAbs (wordDrift P w).2.natAbs ≤ P := by
  have hp : 0 < P := by
    by_cases he : P=0
    · subst P; exact (h.2.1 rfl).elim
    · omega
  obtain ⟨s,hf,hh,_⟩ := h.realizable hp
  exact hh.thirty_four_mul_linf hf

#print axioms FreshPieces.Eight.finite_bound
#print axioms HighwayFrom.thirty_four_mul_linf
#print axioms ConsistentWord.thirty_four_mul_linf

end LangtonsAnt
