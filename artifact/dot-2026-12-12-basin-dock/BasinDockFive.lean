import BasinDockJunction

/-!
# Five visits to the two peaks fix a local word

The time direction depends on the sign. In signed coordinates
it is eastward for q=false and westward for q=true.
-/
namespace LangtonsAnt.Basin.Dock
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina

def Order (reverse : Bool) (x a b : Int) :=
  if reverse then a=x+1 ∧ b=x else a=x ∧ b=x+1

def Timed (s : State) (q : Bool) (r x : Int) (reverse : Bool) (n : Nat) :=
  Pattern s n ∧ rank s q (n+2)=r ∧ rank s q (n+8)=r ∧
    Order reverse x (run s (n+2)).pos.1 (run s (n+8)).pos.1

variable {s : State} {q : Bool} {x y r : Int} {i j n t : Nat}

theorem twice (e : Tip s q x y) : Credit 2 (Touch s q (x+1) (y+1)) := by
  obtain ⟨i,v⟩ := e.low
  have t := e.turn v
  have := t.time
  obtain ⟨a,b,_⟩ := Weir.return_loop t
  refine ⟨[i-2,i+2],by simp;omega,rfl,?_⟩
  intro j h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> assumption

theorem narrow (l : Credit i (Touch s q (x+1-1+1) (r-(x+1)+1+1)))
    (v : Credit j (Touch s q (x+1+1) (r-(x+1)+1))) :
    Row s q (x+1) (r+2) 2 (i+j) := by
  have a : Row s q (x+1) (r+2) 1 i := by
    rw [show x+1-1+1=x+1 by omega] at l
    obtain ⟨_,u,w,b⟩ := l
    exact ⟨_,u,w,fun _ h => Jetty.point (b _ h) (by omega)⟩
  have b := Dike.unit v
  exact a.concat b

theorem five (a : Line s q x r 2) (z : ¬Row s q (x+1) (r+2) 2 6) :
    ∃ n, Timed s q r x q n := by
  have u : Tip s q (x+1-1) (r-(x+1)+1) := by
    rw [show x+1-1=x by omega,show r-(x+1)+1=r-x by omega]
    exact a.tip (by omega) (by omega)
  have v := a.tip (t:=x+1) (by omega) (by omega)
  cases q
  · have l : ¬Credit 4 (Touch s false (x+1-1+1) (r-(x+1)+1+1)) :=
      fun h => z (narrow h (twice v))
    have w : ¬Credit 3 (Touch s false (x+1+1) (r-(x+1)+1)) :=
      fun h => z (Row.concat (a.left (by decide)) (Dike.unit h))
    have e : EndFree s false (x+1-1) (r-(x+1)+1) := by
      simp only [EndFree,Bool.false_eq_true,ite_false]
      rw [show x+1-1=x by omega,show r-(x+1)+1+1=r-(x-1) by omega]
      exact a.west
    obtain ⟨n,p⟩ := rightward u v e l w
    refine ⟨n,p.pattern u,?_⟩
    unfold rank height Order
    have p1 := p.early.low
    have p2 := p.late.low
    unfold Touch at p1 p2
    simp only [p1,p2,sign_twice,Bool.false_eq_true,ite_false,and_true]
    omega
  have l : ¬Credit 3 (Touch s true (x+1-1+1) (r-(x+1)+1+1)) := by
    intro h
    rw [show x+1-1+1=x+1 by omega,show r-(x+1)+1+1=r-x+1 by omega] at h
    have b := a.right (by decide)
    rw [show x+↑(2:Nat)=x+1+↑(1:Nat) by omega] at b
    exact z (Row.concat (Dike.unit h) b)
  have w : ¬Credit 4 (Touch s true (x+1+1) (r-(x+1)+1)) := fun h => z (narrow (twice u) h)
  have e : EndFree s true (x+1) (r-(x+1)) := by
    simp only [EndFree,ite_true]
    rw [show x+1+1=x+↑(2:Nat) by omega,show r-(x+1)-1=r-(x+↑(2:Nat)) by omega]
    exact a.east
  obtain ⟨n,p⟩ := leftward u v e l w
  refine ⟨n,p.pattern v,?_⟩
  unfold rank height Order
  have p1 := p.early.low
  have p2 := p.late.low
  unfold Touch at p1 p2
  simp only [p1,p2,sign_twice,ite_true,true_and]
  omega

end LangtonsAnt.Basin.Dock
