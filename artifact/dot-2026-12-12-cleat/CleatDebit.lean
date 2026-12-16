import CleatBump

/-!
# The residual when the last gap has not yet been paired

Each observed 10 costs four and each 18 costs two, including
the terminal occurrence. Their unpaired residuals are therefore
12 and six, not 16 and eight.
-/
namespace LangtonsAnt.Pigment.Cleat
open Palette Inlet Tack
open scoped Classical
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v w : Nat}

noncomputable def paid (f : FiniteState) (r : Direction) (t v : Nat) :=
  4*count f r t 10 v + 2*count f r t 18 v

noncomputable def debit (f : FiniteState) (r : Direction)
    (t : Nat) (o : Point) (v : Nat) (q : Point) : Int :=
  13*(Bight.level r q-Bight.level r o)-((v:Int)-t)-paid f r t v

def residual (k : Nat) : Nat :=
  if k=10 then 12 else if k=18 then 6 else 26-k

theorem paid_mono (l : u≤v) : paid f r t u≤paid f r t v :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (mono l)) (Nat.mul_le_mul_left _ (mono l))

theorem one (z : Span f r u v p q) :
    debit f r t o v q-debit f r t o u p≤26-((v:Int)-u) := by
  have x := paid_mono (f:=f) (r:=r) (t:=t) (show u≤v by have m := z.eight;omega)
  have y := z.rise
  unfold debit
  omega

theorem exact_last (z : Span f r u v p q) (l : t≤u) (h : v<u+26) :
    debit f r t o v q-debit f r t o u p=residual (v-u) := by
  have m := z.eight
  have y := z.rise
  unfold debit paid
  rw [bump z l 10,bump z l 18]
  by_cases g : v=u+10
  · rw [ite_eq_left g,ite_eq_right (by omega : v≠u+18),show v-u=10 by omega,
      show residual 10=12 from rfl]
    omega
  rw [ite_eq_right g]
  by_cases e : v=u+18
  · rw [ite_eq_left e,show v-u=18 by omega,show residual 18=6 from rfl]
    omega
  rw [ite_eq_right e,residual,ite_eq_right (by omega : v-u≠10),ite_eq_right (by omega : v-u≠18)]
  omega

#print axioms paid_mono
#print axioms one
#print axioms exact_last
end LangtonsAnt.Pigment.Cleat
