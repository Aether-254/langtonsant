import ForelandLocal

/-!
# Distance to a point outside an arbitrary old set

Truncating a cone of negative sup distance makes its base
constant on a possibly disconnected family of cells. No convex
hull, bounding rectangle, or connectedness assumption is used.
-/
namespace LangtonsAnt.Foreland
set_option maxHeartbeats 860000
variable {F : Point → Int} {s : State} {p q : Point}
  {i j k n N B C L a b : Nat} {h : Int}

def cone (q : Point) (D : Nat) (p : Point) :=
  -(min (D:Int) (box p q:Int))

theorem cone_top (q : Point) (D : Nat) : cone q D q=0 := by
  have z : box q q=0 := by simp [box]
  unfold cone
  rw [z]
  omega

theorem cone_low (w : B≤box p q) : cone q B p= -(B:Int) := by
  unfold cone;omega

theorem cone_scale (q : Point) (B : Nat) : Scale (cone q B) 42 := by
  intro x y
  have v := triangle y x q
  rw [box_swap y x] at v
  unfold cone;omega

theorem crater (u : EastClock) (l : i≤N)
    (a : ∀ t≤i, B≤box (run s t).pos (run s N).pos)
    (w : ∀ t<N, s.board (run s t).pos=true → B≤box (run s t).pos (run s N).pos) :
    42*B ≤ N-i+cost 42 := by
  let F := cone (run s N).pos B
  have y (t : Nat) (m : t≤i) : height F s t= -(B:Int) := cone_low (a t m)
  have b : F s.pos= -(B:Int) := y 0 (Nat.zero_le _)
  have f : Below F s N := by
    intro t e k
    rw [b,show height F s t= -(B:Int) from cone_low (w t e k)];omega
  have d := f.restart l (by rw [b,y i (by omega)];omega)
    (fun t e => by rw [y t (by omega),y i (by omega)];omega)
  have c : Scale F 42 := cone_scale _ _
  have v := c.clock c.slope u _ _ d
  unfold height at v
  rw [←run_add,show i+(N-i)=N by omega,show F (run s i).pos= -(B:Int) from y i (by omega),
    show F (run s N).pos=0 from cone_top _ _] at v
  omega

#print axioms cone_top
#print axioms cone_low
#print axioms cone_scale
#print axioms crater
end LangtonsAnt.Foreland
