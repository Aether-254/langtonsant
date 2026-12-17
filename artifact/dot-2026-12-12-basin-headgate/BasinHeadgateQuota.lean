import BasinHeadgateFree

/-!
# Five-column equality determines all four signed junction values

A total of at most sixteen peak visits saturates every Dike
inequality here. The two junction terms adjacent to the central
low must be −2 and +2, independently of the frame sign.
-/
namespace LangtonsAnt.Basin.Headgate
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Cove
open Weir Levee Sluice

variable {s : State} {q : Bool} {r x y z w : Int} {m n d u i j k t : Nat}

theorem quota {a b c d : Int} {i j k l n : Nat}
    (p : (if q then 6 else 9)+a≤3*(i:Int))
    (t : 11+b-a≤3*(j:Int))
    (u : 11+c-b≤3*(k:Int))
    (v : 11+d-c≤3*(l:Int))
    (w : (if q then 9 else 6)-d≤3*(n:Int))
    (ha : -2≤a ∧ a≤2) (hb : b= -2 ∨ b=0 ∨ b=2)
    (hc : c= -2 ∨ c=0 ∨ c=2) (hd : -2≤d ∧ d≤2)
    (e : i+j+k+l+n≤16) :
    a=0 ∧ b= -2 ∧ c=2 ∧ d=0 ∧ j=3 ∧ k=5 ∧ l=3 ∧
      i=(if q then 2 else 3) ∧ n=(if q then 3 else 2) := by
  cases q <;> simp only [Bool.false_eq_true,ite_false,ite_true] at p w ⊢ <;> omega

theorem options (s : State) (q : Bool) (x y : Int) :
    value s q x y= -2 ∨ value s q x y=0 ∨ value s q x y=2 := by
  unfold value
  split <;> first | omega | (split <;> omega)

theorem bill {i j k l n : Nat}
    (u : ¬Row s q (x+1) (r+2) 5 17)
    (a : Row s q (x+1) (r+2) 1 i)
    (b : Row s q (x+1+1) (r+2) 1 j)
    (c : Row s q (x+2+1) (r+2) 1 k)
    (d : Row s q (x+3+1) (r+2) 1 l)
    (e : Row s q (x+4+1) (r+2) 1 n) :
    i+j+k+l+n≤16 := by
  rw [show x+1+1=x+1+↑(1:Nat) by omega] at b
  have ab := Row.concat a b
  rw [show x+2+1=x+1+↑(1+1:Nat) by omega] at c
  have abc := Row.concat ab c
  rw [show x+3+1=x+1+↑(1+1+1:Nat) by omega] at d
  have abcd := Row.concat abc d
  rw [show x+4+1=x+1+↑(1+1+1+1:Nat) by omega] at e
  have all := Row.concat abcd e
  apply Nat.le_of_not_gt
  intro z
  exact u (Cove.cut all z)

end LangtonsAnt.Basin.Headgate
