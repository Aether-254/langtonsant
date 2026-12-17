import KeelsonCredit

/-!
# The signed bound at every gap of at least 28

The coarse horizontal cap allows one column of gain before
the delay takes effect. The pivot residue removes that gain
at the exact threshold 28, including for negative X.
-/
namespace LangtonsAnt.Pigment.Keelson
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v D : Nat} {x y : Int}

theorem cap (z : Span f r t u o p) :
    X r p-X r o≤1 ∨ 2*(X r p-X r o)+28≤(u:Int)-t := by
  by_cases h : t+20≤u
  · exact local_cap z h
  rcases Wake.roster z with ⟨_,a,m⟩|⟨_,_,a,m⟩|⟨_,_,a,_⟩|⟨_,a⟩
  · rw [m,(moved ..).1];left;simp only;omega
  · rw [m,(moved ..).1];left;simp only;omega
  · omega
  omega

theorem large (z : Span f r t u o p) (l : t+28≤u) :
    2*(X r p-X r o)+28≤(u:Int)-t := by
  have w := cap z
  have h := (credit z).1
  omega

theorem four (z : Span f r t u o p) (l : u≤t+28)
    (a : ((u:Int)-t)%4=0) : X r p≤X r o := by
  have w := cap z
  have h := (credit z).1
  omega

theorem singleton (z : Span f r t u o p) (l : t+28≤u) :
    14*(Bight.level r p-Bight.level r o)+2*(X r p-X r o)≤(u:Int)-t := by
  have h := z.rise
  have m := large z l
  omega

#print axioms cap
#print axioms large
#print axioms four
#print axioms singleton
end LangtonsAnt.Pigment.Keelson
