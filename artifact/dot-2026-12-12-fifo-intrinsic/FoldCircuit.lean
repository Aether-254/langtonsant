import FoldFollow

/-!
# A circuit is exactly a successful signature

A nonempty closed route repeats at every occurrence of its source
signature. Consequently the successful test is pointwise equivalent
to a closed route with the specified rise and clock, not merely
equivalent after quantifying over all start signatures.
-/

namespace LangtonsAnt.FreshPieces.Fold
open DiagonalStrip EastExcursionReplay

variable {s : State} {X Y d : Int} {t n q P : Nat} {v : Point} {l : List Int}

theorem Complete.repeat (h : Complete s X Y l t) (e : Route n l l d q) (k : Nat) :
    Complete s (X+k*(n:Int)) (Y+k*d) l (t+q*k) := by
  induction k with
  | zero => simpa only [Int.natCast_zero,Int.zero_mul,Int.add_zero,
      Nat.mul_zero,Nat.add_zero] using h
  | succ k ih =>
    rw [Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_mul,Int.one_mul,
      Nat.mul_succ,←Int.add_assoc,←Int.add_assoc Y,←Nat.add_assoc]
    exact ih.follow e

theorem Complete.circuit (h : Complete s X Y l t) (e : Route n l l d q) (hn : 0<n) :
    HighwayFrom s t q (n,d) := by
  have hs := (h.pump (h.follow e) (by omega)).2
  rwa [show t+q-t=q by omega,show X+(n:Int)-X=n by omega,show Y+d-Y=d by omega] at hs

theorem Route.to_test (e : Route n l l d q) (hn : 0<n) :
    test (n,d) q l=true := by
  obtain ⟨s,X,Y,t,h⟩ := e.source hn
  have g := h.repeat e (t+q)
  have hp : Panel s t q (n,d) (X+((t+q:Nat):Int)*n) := by
    refine ⟨h.circuit e hn,show 0<(n:Int) by omega,e.positive hn,?_⟩
    intro j hj
    have hh : ((t+q:Nat):Int)≤((t+q:Nat):Int)*n := by
      simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left
        (show (1:Int)≤(n:Int) by omega) (Int.natCast_nonneg (t+q))
    have := x_le_xstart_add_time s j
    have := h.before
    omega
  exact hp.emits_test g.white g.emits

theorem test_iff_route (hm : 0<v.1) :
    test v P l=true ↔ Route v.1.toNat l l v.2 P := by
  refine ⟨test_route,?_⟩
  intro hr
  have hh := hr.to_test (by omega)
  rw [Int.toNat_of_nonneg (Int.le_of_lt hm)] at hh
  exact hh

theorem Complete.test_highway (h : Complete s X Y l t)
    (he : test v P l=true) : HighwayFrom s t P v := by
  have hm := (test_positive he).1
  have hh := h.circuit (test_route he) (by omega)
  rw [Int.toNat_of_nonneg (Int.le_of_lt hm)] at hh
  exact hh

#print axioms Complete.repeat
#print axioms Complete.circuit
#print axioms Route.to_test
#print axioms test_iff_route
#print axioms Complete.test_highway

end LangtonsAnt.FreshPieces.Fold
