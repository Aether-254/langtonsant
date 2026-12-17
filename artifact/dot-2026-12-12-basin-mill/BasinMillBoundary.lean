import BasinHeadgateReport

/-!
# Two folded charges at either end of a long run

The exterior groups below each number 1 modulo three. Summing
the interior junction inequalities into them leaves a five-group
problem with exactly the end charges used in the five-column Headgate proof.
-/
namespace LangtonsAnt.Basin.Mill
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Cove
open Weir Levee Sluice Headgate

variable {s : State} {q : Bool} {r x y z w : Int} {m n d u i j k t : Nat}


variable {a b : Nat}

theorem first (v : Run s q x r m) (hm : m=5+3*(a+b)) (hz : z=x+↑(3*a)) :
    ∃ i : Nat, Row s q (x+1) (r+2) (3*a+1) i ∧
      (if q then 6 else 9)+33*(a:Int)+Dike.V s q r (z+1) ≤ 3*(i:Int) := by
  obtain ⟨i,p,c⟩ := Dike.left v (by omega)
  obtain ⟨j,t,w⟩ := Dike.interior v (t:=x+1) (n:=3*a) (by omega) (by omega)
  rw [show x+1+↑(3*a)=z+1 by omega] at w
  rw [show x+1+1=x+1+↑(1:Nat) by omega] at t
  rw [show 3*a+1=1+3*a by omega]
  exact ⟨i+j,Row.concat p t,by omega⟩

theorem last (v : Run s q x r m) (hm : m=5+3*(a+b)) (hz : z=x+↑(3*a)) :
    ∃ n : Nat, Row s q (z+4+1) (r+2) (3*b+1) n ∧
      (if q then 9 else 6)+33*(b:Int)-Dike.V s q r (z+4) ≤ 3*(n:Int) := by
  obtain ⟨i,p,c⟩ := Dike.right v (by omega)
  obtain ⟨j,t,w⟩ := Dike.interior v (t:=z+4) (n:=3*b) (by omega) (by omega)
  rw [show z+4+↑(3*b)=x+m-1 by omega] at w
  rw [show x+m=z+4+1+↑(3*b) by omega] at p
  exact ⟨j+i,Row.concat t p,by omega⟩

theorem total {i j k l n : Nat} (hm : m=5+3*(a+b)) (hz : z=x+↑(3*a))
    (u : ¬Row s q (x+1) (r+2) m (Dike.peaks m+1))
    (p : Row s q (x+1) (r+2) (3*a+1) i)
    (t : Row s q (z+1+1) (r+2) 1 j)
    (v : Row s q (z+2+1) (r+2) 1 k)
    (w : Row s q (z+3+1) (r+2) 1 l)
    (e : Row s q (z+4+1) (r+2) (3*b+1) n) :
    i+j+k+l+n≤16+11*(a+b) := by
  rw [show z+1+1=x+1+↑(3*a+1:Nat) by omega] at t
  have ab := Row.concat p t
  rw [show z+2+1=x+1+↑(3*a+1+1:Nat) by omega] at v
  have abc := Row.concat ab v
  rw [show z+3+1=x+1+↑(3*a+1+1+1:Nat) by omega] at w
  have abcd := Row.concat abc w
  rw [show z+4+1=x+1+↑(3*a+1+1+1+1:Nat) by omega] at e
  have all := Row.concat abcd e
  rw [show 3*a+1+1+1+1+(3*b+1)=m by omega] at all
  apply Nat.le_of_not_gt
  intro h
  exact u (Cove.cut all (by unfold Dike.peaks;omega))

end LangtonsAnt.Basin.Mill
