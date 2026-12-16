import CleatPrice
import SparPair
import YokeBound

/-!
# Every unfinished residual is paid by the next gap

When the residual is 12 the preceding gap must be ten,
and 38 is available. In every other case the residual is
at most six and the shared 32-step bound suffices.
-/
namespace LangtonsAnt.Pigment.Cleat
open Palette Inlet Tack
open scoped Classical
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v w : Nat}

theorem pair {origin : Point} (z : Span f r j u p q) (l : u<j+26) (h : t≤j)
    (x : Span f r u v q o) :
    debit f r t origin v o≤debit f r t origin j p := by
  have y := Mast.parity z
  have a := Yoke.next z (by omega) x
  have b := exact_last (o:=origin) z h l
  have c := one (o:=origin) (t:=t) x
  rcases costs z l with ⟨k,m⟩|⟨_,m⟩
  · have d := Spar.gap z k x;omega
  omega

theorem order (z : Train f.toState r t o u p w) : t≤u := by
  by_cases h : Bight.level r o=Bight.level r p
  · exact Nat.le_of_eq (Tack.unique z.ends.1 z.ends.2.1 h).1
  have b := z.ends.2.2
  exact Nat.le_of_lt (Cairn.earlier z.ends.1 z.ends.2.1 (by omega))

#print axioms pair
#print axioms order
end LangtonsAnt.Pigment.Cleat
