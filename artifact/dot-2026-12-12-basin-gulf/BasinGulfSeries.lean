import BasinGulfPair
import BasinGulfSink

/-!
# Explicit cofinal sequences in the same fixed orientation

The index n controls the time of virginity, both perpendicular
margins, and both spatial escape coordinates. In the sinking branch
it additionally bounds the two ranks above by −n and −n−14.
Nothing here says every time or every deficient column descends.
-/
namespace LangtonsAnt.Basin.Gulf
open Grid

structure Sample (s : State) (w : Nat) (q : Bool) (n : Nat) where
  x : Int
  a : Int
  X : Int
  y : Int
  east : (n:Int)≤x
  south : a≤ -(n:Int)
  record : Sharp s w q x a X y
  anchor : Virgin s q x a n n
  endpoint : Virgin s q X y n n

variable {s : State} {w : Nat} {q : Bool} {L H : Int} {n : Nat}

theorem Sample.both_late (e : Sample s w q n) :
    (∃ i, n<i ∧ (run s i).pos=(e.x,sign q e.a)) ∧
    (∃ j, n<j ∧ (run s j).pos=(e.X,sign q e.y)) := by
  obtain ⟨i,hi⟩ := e.record.first.start
  obtain ⟨j,hj⟩ := e.record.first.low
  refine ⟨⟨i,?_,hi⟩,⟨j,?_,hj⟩⟩
  · apply Nat.lt_of_not_ge
    intro hh
    have := (e.anchor i hh).1
    rw [hi] at this
    dsimp only at this
    omega
  apply Nat.lt_of_not_ge
  intro hh
  have := (e.endpoint j hh).1
  rw [hj] at this
  dsimp only at this
  omega

theorem Sinks.series (h : Sinks s w q) (hf : FiniteSupport s.board) (g : Gone s q) :
    ∃ f : (n : Nat) → Sample s w q n, ∀ n,
      (f n).x+(f n).a≤ -(n:Int) ∧ (f n).X+(f n).y≤ -(n:Int)-14 := by
  have m (n : Nat) : ∃ e : Sample s w q n, e.x+e.a≤ -(n:Int) ∧ e.X+e.y≤ -(n:Int)-14 := by
    obtain ⟨x,a,X,y,hx,ha,b,hr,u,v⟩ :=
      Samples.frontier h hf g n (-(n:Int)) (-(n:Int)-14) n n
    refine ⟨⟨x,a,X,y,hx,ha,b,u,v⟩,?_,hr⟩
    dsimp only
    have := b.gap
    omega
  exact ⟨fun n => Classical.choose (m n),fun n => Classical.choose_spec (m n)⟩

theorem Ledge.series (h : Ledge s w q L) (hf : FiniteSupport s.board) (g : Gone s q) :
    ∃ f : (n : Nat) → Sample s w q n, ∀ n,
      (f n).x+(f n).a=L+14 ∧ (f n).X+(f n).y=L := by
  have m (n : Nat) : ∃ e : Sample s w q n, e.x+e.a=L+14 ∧ e.X+e.y=L := by
    obtain ⟨x,a,X,y,hx,ha,b,hr,u,v⟩ :=
      Samples.frontier h hf g n (-(n:Int)) 0 n n
    refine ⟨⟨x,a,X,y,hx,ha,b,u,v⟩,?_,hr⟩
    dsimp only
    have := b.gap
    omega
  exact ⟨fun n => Classical.choose (m n),fun n => Classical.choose_spec (m n)⟩

theorem Paired.series (p : Paired s w q L H) (hf : FiniteSupport s.board) (g : Gone s q) :
    ∃ (f : (n : Nat) → Sample s w q n)
      (r : (n : Nat) → Sample (rotateState (Grid.roll q) s) w (!q) n), ∀ n,
      (f n).x+(f n).a=L+14 ∧ (f n).X+(f n).y=L ∧
      (r n).x+(r n).a= -H+14 ∧ (r n).X+(r n).y= -H := by
  obtain ⟨f,hf'⟩ := Ledge.series p.direct hf g
  obtain ⟨r,hr⟩ := Ledge.series p.transverse (finiteSupport_rotate hf _) g.turn
  exact ⟨f,r,fun n => ⟨(hf' n).1,(hf' n).2,hr n⟩⟩

end LangtonsAnt.Basin.Gulf
