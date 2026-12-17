import BasinHeadgateQuota

/-!
# A five-run with only sixteen peaks leaves two three-hit caps

Substituting a fourth visit in either of the two adjacent
columns would raise the peak row count to seventeen.
-/
namespace LangtonsAnt.Basin.Headgate
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Cove
open Weir Levee Sluice

variable {s : State} {q : Bool} {r x y z w : Int} {m n d u i j k t : Nat}

theorem restrictions (a : Run s q x r 5)
    (u : ¬Row s q (x+1) (r+2) 5 17) :
    ¬Heavy s q (x+1) (r-(x+1)) ∧ ¬Heavy s q (x+3) (r-(x+3)) ∧
      value s q (x+2) (r-(x+2))= -2 ∧ value s q (x+3) (r-(x+3))=2 := by
  obtain ⟨i,l,p⟩ := Dike.left a (by decide)
  obtain ⟨j,b,v⟩ := Dike.one a (t:=x+1) (by omega) (by omega)
  obtain ⟨k,c,w⟩ := Dike.one a (t:=x+2) (by omega) (by omega)
  obtain ⟨m,d,y⟩ := Dike.one a (t:=x+3) (by omega) (by omega)
  obtain ⟨n,g,z⟩ := Dike.right a (by decide)
  rw [show x+1+1=x+2 by omega] at v
  rw [show x+2+1=x+3 by omega] at w
  rw [show x+3+1=x+4 by omega] at y
  rw [show x+↑(5:Nat)-1=x+4 by omega] at z
  rw [show x+↑(5:Nat)=x+4+1 by omega] at g
  have s0 := bill u l b c d g
  obtain ⟨_,j2,j3,_,e1,e2,e3,ai,an⟩ := quota p v w y z
    (Levee.range _ _ _ _) (options _ _ _ _) (options _ _ _ _) (Levee.range _ _ _ _) s0
  refine ⟨?_,?_,j2,j3⟩
  · intro h
    have bound := bill u l (Dike.unit h) c d g
    cases q <;> simp only [Bool.false_eq_true,ite_false,ite_true] at ai an <;> omega
  intro h
  have bound := bill u l b c (Dike.unit h) g
  cases q <;> simp only [Bool.false_eq_true,ite_false,ite_true] at ai an <;> omega

theorem line (a : Line s q x r 5) : Run s q x r 5 := by
  refine ⟨⟨a.chain.start,a.chain.blank,by omega,?_⟩,a.chain.low⟩
  intro t l h
  exact a.rim l h

end LangtonsAnt.Basin.Headgate
