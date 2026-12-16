import GraftExit

/-!
# The first exit from a diamond has two normalized incoming directions

Choose a quarter-turn sending the new site to the closed northeast
quadrant. Its normalized weight equals the old radius plus one. The
heading is then east or north, including exits at vertices.
-/
namespace LangtonsAnt.Pigment.Kite
open Palette
set_option maxHeartbeats 700000
variable {K N i : Nat} {s : State} {r : Direction} {p : Point}

def size (p : Point) := p.1.natAbs+p.2.natAbs

theorem compare (p : Point) : norm p≤size p ∧ size p≤2*norm p := by
  unfold size norm
  omega

theorem invariant (r : Direction) (p : Point) : size (rotatePoint r p)=size p := by
  cases r <;> simp [rotatePoint,size] <;> omega

theorem support (r : Direction) (p : Point) :
    weight (rotatePoint r p)≤(size p:Int) := by
  rw [←invariant r p]
  unfold weight size
  omega

theorem quadrant (p : Point) : ∃ r, weight (rotatePoint r p)=(size p:Int) := by
  by_cases x : 0≤p.1
  · by_cases y : 0≤p.2
    · exact ⟨.north,by simp only [weight,rotatePoint,size];omega⟩
    exact ⟨.west,by simp only [weight,rotatePoint,size];omega⟩
  by_cases y : 0≤p.2
  · exact ⟨.east,by simp only [weight,rotatePoint,size];omega⟩
  exact ⟨.south,by simp only [weight,rotatePoint,size];omega⟩

theorem travel (p : Point) (d : Direction) : size (move p d)≤size p+1 := by
  cases d <;> simp only [size,move] <;> omega

theorem one (s : State) (i : Nat) : size (run s (i+1)).pos≤size (run s i).pos+1 :=
  travel (run s i).pos (run s (i+1)).dir

structure First (s : State) (K i : Nat) : Prop where
  past : ∀ j<i, size (run s j).pos≤K
  new : size (run s i).pos=K+1
  late : 0<i

theorem leave (s : State) (l : 2*(norm s.pos+N)≤K) : ∃ i>N, First s K i := by
  obtain ⟨u,h⟩ := Graft.farther s K
  have a : ∃ m, K<size (run s m).pos :=
    ⟨u,Nat.lt_of_lt_of_le h (compare _).1⟩
  obtain ⟨i,b,e⟩ := exists_first_nat _ a
  have n := Graft.dist s i
  have j := (compare (run s i).pos).2
  have p : N<i := by omega
  refine ⟨i,p,fun k y => Nat.le_of_not_lt (e k y),?_,by omega⟩
  cases i with
  | zero => omega
  | succ i =>
    have q := e i (by omega)
    have w := one s i
    omega

theorem First.face (a : First s K i) :
    ∃ r, weight (rotatePoint r (run s i).pos)=(K:Int)+1 ∧
      (rotateDir r (run s i).dir=.east ∨ rotateDir r (run s i).dir=.north) := by
  obtain ⟨r,e⟩ := quadrant (run s i).pos
  rw [a.new,show ((K+1:Nat):Int)=(K:Int)+1 by omega] at e
  refine ⟨r,e,?_⟩
  cases i with
  | zero => exact False.elim ((Nat.lt_irrefl 0) a.late)
  | succ i =>
    have x := a.past i (by omega)
    have y := support r (run s i).pos
    have q : (run s (i+1)).pos=move (run s i).pos (run s (i+1)).dir := rfl
    rw [q,rotatePoint_move] at e
    cases d : rotateDir r (run s (i+1)).dir <;> rw [d] at e <;>
      simp only [weight,move] at e y <;> first | exact .inl rfl | exact .inr rfl | omega

#print axioms invariant
#print axioms support
#print axioms leave
#print axioms First.face
end LangtonsAnt.Pigment.Kite
