import BasinCisternClash

/-!
# A true two-column run has at least six peak queries

For the lower sign the early peak is on the west part of the pair;
for the upper sign it is on the east part. In each case failure of
the six-visit estimate gives exactly the forbidden peak capacities.
-/
namespace LangtonsAnt.Basin.Cistern
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Dock

variable {s : State} {q : Bool} {x y r z w : Int} {i j n t : Nat}

theorem six (a : Line s q x r 2) : Row s q (x+1) (r+2) 2 6 := by
  apply Classical.byContradiction
  intro z
  have start := a.chain.start
  have u : Tip s q (x+1-1) (r-(x+1)+1) := by
    rw [show x+1-1=x by omega,show r-(x+1)+1=r-x by omega]
    exact a.tip (by omega) (by omega)
  have v := a.tip (t:=x+1) (by omega) (by omega)
  cases q
  · have l : ¬Credit 4 (Touch s false (x+1-1+1) (r-(x+1)+1+1)) :=
      fun h => z (Dock.narrow h (Dock.twice v))
    have w : ¬Credit 3 (Touch s false (x+1+1) (r-(x+1)+1)) :=
      fun h => z (Row.concat (a.left (by decide)) (Dike.unit h))
    have e : EndFree s false (x+1-1) (r-(x+1)+1) := by
      simp only [EndFree,Bool.false_eq_true,ite_false]
      rw [show x+1-1=x by omega,show r-(x+1)+1+1=r-(x-1) by omega]
      exact a.west
    obtain ⟨n,p⟩ := rightward u v e l w
    exact clash p u (by omega) l w
  have l : ¬Credit 3 (Touch s true (x+1-1+1) (r-(x+1)+1+1)) := by
    intro h
    rw [show x+1-1+1=x+1 by omega,show r-(x+1)+1+1=r-x+1 by omega] at h
    have b := a.right (by decide)
    rw [show x+↑(2:Nat)=x+1+↑(1:Nat) by omega] at b
    exact z (Row.concat (Dike.unit h) b)
  have w : ¬Credit 4 (Touch s true (x+1+1) (r-(x+1)+1)) := fun h => z (Dock.narrow (Dock.twice u) h)
  have e : EndFree s true (x+1) (r-(x+1)) := by
    simp only [EndFree,ite_true]
    rw [show x+1+1=x+↑(2:Nat) by omega,show r-(x+1)-1=r-(x+↑(2:Nat)) by omega]
    exact a.east
  obtain ⟨n,p⟩ := leftward u v e l w
  exact clash p v (by omega) w l

end LangtonsAnt.Basin.Cistern
