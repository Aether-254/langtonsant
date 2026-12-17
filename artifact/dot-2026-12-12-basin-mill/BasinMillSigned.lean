import BasinMillBoundary

/-!
# Three middle groups keep their signed load under saturation

Taking a multiple of three columns into either end group does not
weaken the interior requests of a saturated five-group window.
-/
namespace LangtonsAnt.Basin.Mill
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Cove
open Weir Levee Sluice Headgate

variable {s : State} {q : Bool} {r x y z w : Int} {m n d u i j k t : Nat}


theorem signed {a b : Nat} (v : Run s q x r m) (hm : m=5+3*(a+b))
    (hz : z=x+↑(3*a)) (u : ¬Row s q (x+1) (r+2) m (Dike.peaks m+1)) :
    ¬Heavy s q (z+1) (r-(z+1)) ∧ ¬Heavy s q (z+3) (r-(z+3)) ∧
      value s q (z+2) (r-(z+2))= -2 ∧ value s q (z+3) (r-(z+3))=2 := by
  obtain ⟨i,l,p⟩ := first v hm hz
  obtain ⟨j,jr,t⟩ := Dike.one v (t:=z+1) (by omega) (by omega)
  obtain ⟨k,c,w⟩ := Dike.one v (t:=z+2) (by omega) (by omega)
  obtain ⟨o,d,y⟩ := Dike.one v (t:=z+3) (by omega) (by omega)
  obtain ⟨n,g,f⟩ := last v hm hz
  rw [show z+1+1=z+2 by omega] at t
  rw [show z+2+1=z+3 by omega] at w
  rw [show z+3+1=z+4 by omega] at y
  have s0 := total hm hz u l jr c d g
  have h1 : -2≤Dike.V s q r (z+1) ∧ Dike.V s q r (z+1)≤2 := Levee.range _ _ _ _
  have h4 : -2≤Dike.V s q r (z+4) ∧ Dike.V s q r (z+4)≤2 := Levee.range _ _ _ _
  have pi : 11*a≤i := by split at p <;> omega
  have pn : 11*b≤n := by split at f <;> omega
  obtain ⟨_,j2,j3,_,e1,e2,e3,ai,an⟩ :=
    quota (i:=i-11*a) (n:=n-11*b) (q:=q) (by omega) t w y (by omega)
      h1 (options _ _ _ _) (options _ _ _ _) h4 (by omega)
  refine ⟨?_,?_,j2,j3⟩
  · intro h
    have bound := total hm hz u l (Dike.unit h) c d g
    cases q <;> simp only [Bool.false_eq_true,ite_false,ite_true] at ai an <;> omega
  intro h
  have bound := total hm hz u l jr c (Dike.unit h) g
  cases q <;> simp only [Bool.false_eq_true,ite_false,ite_true] at ai an <;> omega

theorem runOf (a : Line s q x r m) : Run s q x r m := by
  refine ⟨⟨a.chain.start,a.chain.blank,by omega,?_⟩,a.chain.low⟩
  intro t l h
  exact a.rim l h

end LangtonsAnt.Basin.Mill
