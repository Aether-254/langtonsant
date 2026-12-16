import RidgeMachine

namespace LangtonsAnt.Oblique.Ridge

structure Stop (s : State) (A Y : Int) (N : Nat) : Prop where
  axis : Y%2 = axisParity s
  endX : A+7 ≤ (run s N).pos.1
  endH : weight (run s N).pos = Y
  east : ∀ i, i ≤ N → (run s i).pos.1 < A+13
  past : ∀ i, i < N → A-1 ≤ (run s i).pos.1 → Y < weight (run s i).pos

def V (u : Bool) : Direction := if u then .north else .south
def H (e : Bool) : Direction := if e then .east else .west

structure At (s : State) (A Y : Int) (k h : Nat) (d : Direction) : Prop where
  col : s.pos.1 = A+k+h
  height : weight s.pos = Y+h
  dir : s.dir = d

def Outside (s : State) (A Y : Int) (q : Nat) :=
  s.pos.1-A-(weight s.pos-Y) < q

variable {s : State} {A Y : Int} {k q h N i : Nat} {d : Direction} {u e c : Bool}

theorem Stop.after (hs : Stop s A Y N) (hi : i ≤ N) :
    Stop (run s i) A Y (N-i) := by
  have ht : run (run s i) (N-i) = run s N := by rw [←run_add,show i+(N-i)=N by omega]
  exact ⟨hs.axis.trans (axisParity_run s i).symm,by rw [ht];exact hs.endX,
    by rw [ht];exact hs.endH,fun j hj => by rw [←run_add];exact hs.east _ (by omega),
    fun j hj => by rw [←run_add];exact hs.past _ (by omega)⟩

theorem Stop.next (hs : Stop s A Y N) (hn : 0 < N) : Stop (step s) A Y (N-1) :=
  hs.after (by omega : 1 ≤ N)

theorem Stop.outside (hs : Stop s A Y N) (hq : q ≤ 3) (ho : Outside s A Y q) :
    0 < N := by
  cases N with
  | succ _ => omega
  | zero =>
    have hx := hs.endX
    have hh := hs.endH
    rw [run_zero] at hx hh
    unfold Outside at ho
    omega

theorem At.space (ht : At s A Y k h d) (hs : Stop s A Y N) : k+h ≤ 12 := by
  have hn : s.pos.1 < A+13 := hs.east 0 (by omega)
  have := ht.col
  omega

theorem At.start (ht : At s A Y k h d) (hs : Stop s A Y N) (ha : 0 < h) : 0 < N := by
  cases N with
  | succ _ => omega
  | zero =>
    have hn := hs.endH
    rw [run_zero,ht.height] at hn
    omega

theorem At.floor (ht : At s A Y k h d) (hs : Stop s A Y N) (hz : h = 0) : 7 ≤ k := by
  have hx := ht.col
  have hh := ht.height
  cases N with
  | succ n =>
    have hn : Y < weight s.pos := hs.past 0 (by omega) (by rw [run_zero];omega)
    omega
  | zero =>
    have hn := hs.endX
    rw [run_zero] at hn
    omega

theorem At.even (ht : At s A Y k h (V u)) (hs : Stop s A Y N) : h%2 = 0 := by
  have ha := hs.axis
  unfold axisParity at ha
  rw [ht.height,ht.dir] at ha
  cases u <;> simp [V,Direction.horizontal] at ha <;> omega

theorem At.side (ht : At s A Y k h (V u)) (hh : 0 < h) (hc : s.board s.pos=c) :
    At (step s) A Y k (shift h (u != c)) (H (u != c)) := by
  have hx := ht.col
  have hw := ht.height
  cases u <;> cases c <;> constructor <;>
    simp [step,hc,ht.dir,V,H,turn,Direction.left,Direction.right,move,shift,weight] at hx hw ⊢ <;>
    first | rfl | omega

theorem At.rise (ht : At s A Y k h (H e)) (hk : 0 < k)
    (hh : 0 < h) (hc : s.board s.pos=c) :
    At (step s) A Y (shift k (!(e == c))) (shift h (e == c)) (V (e == c)) := by
  have hx := ht.col
  have hw := ht.height
  cases e <;> cases c <;> constructor <;>
    simp [step,hc,ht.dir,V,H,turn,Direction.left,Direction.right,move,shift,weight] at hx hw ⊢ <;>
    first | rfl | omega

theorem At.top_return (ht : At s A Y 0 h (H e)) (hc : s.board s.pos=c) (he : e=c) :
    Outside (step s) A Y 0 := by
  have hx := ht.col
  have hw := ht.height
  rw [←he] at hc
  cases e <;> simp [Outside,step,ht.dir,hc,H,turn,Direction.left,Direction.right,move,weight] at hx hw ⊢ <;> omega

theorem At.top_enter (ht : At s A Y 0 h (H e)) (hh : 0 < h)
    (hc : s.board s.pos=c) (he : e ≠ c) :
    At (step s) A Y 1 (h-1) (V false) := by
  have hx := ht.col
  have hw := ht.height
  cases e <;> cases c <;> first | contradiction | constructor <;>
    simp [step,hc,ht.dir,V,H,turn,Direction.left,Direction.right,move,weight] at hx hw ⊢ <;>
    first | rfl | omega

end LangtonsAnt.Oblique.Ridge
