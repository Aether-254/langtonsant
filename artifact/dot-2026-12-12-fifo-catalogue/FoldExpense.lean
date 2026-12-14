import FoldBitSample

/-!
# Elementary clocks for height ledgers

Between successive east arrivals at one column the time gap is a
positive multiple of four. It also pays at least twice the change
of height. A reset launch which actually returns pays for motion
both out to its peak and back to x=−1.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

private def offset (s : State) : Int := if s.dir.horizontal then 0 else 1

private def Budget (s t : State) (n : Nat) :=
  2*(t.pos.1-s.pos.1)+offset t≤n+offset s ∧
  2*(s.pos.1-t.pos.1)+offset t≤n+offset s ∧
  2*(t.pos.2-s.pos.2)+offset s≤n+offset t ∧
  2*(s.pos.2-t.pos.2)+offset s≤n+offset t ∧
  (2*(t.pos.1-s.pos.1)+offset t-offset s-n)%4=0

private theorem tick_budget (s : State) : Budget s (step s) 1 := by
  cases hd : s.dir <;> cases hc : s.board s.pos <;>
    simp [Budget,offset,step,hd,hc,move,turn,Direction.horizontal,
      Direction.left,Direction.right] <;> omega

private theorem run_budget (s : State) (n : Nat) : Budget s (run s n) n := by
  induction n with
  | zero => simp [Budget]
  | succ n ih =>
    have hh := tick_budget (run s n)
    rw [run_succ]
    unfold Budget at *
    omega

def toll (x y : Int) := max 1 ((y-x).natAbs/2)

variable {s : State} {a b n F : Nat} {X : Int}

theorem arrival_cost (hs : s.pos.1=0) (hd : s.dir=.east)
    (ha : Crossing X s a) : 2*X≤(a:Int)+1 := by
  obtain ⟨hp,he⟩ := crossing_pose ha
  have hh := (run_budget s (a+1)).1
  simp only [offset,hp,he,hs,hd,Direction.horizontal,ite_true] at hh
  omega

theorem gap_cost (ha : Crossing X s a) (hb : Crossing X s b) (hab : a<b) :
    4*toll (row s a) (row s b)≤b-a := by
  have hh := run_budget (run s (a+1)) (b-a)
  rw [←run_add,show a+1+(b-a)=b+1 by omega] at hh
  obtain ⟨hpa,hda⟩ := crossing_pose ha
  obtain ⟨hpb,hdb⟩ := crossing_pose hb
  simp only [Budget,offset,hpa,hda,hpb,hdb,Direction.horizontal,ite_true] at hh
  rw [toll,row,row,hpa,hpb]
  simp only
  omega

theorem peak_cost (hs : s.pos.1=0) (hd : s.dir=.east)
    (hw : (returned F s).pos.1<0) (hn : n<duration F s) :
    4*(run s n).pos.1+2≤F := by
  obtain ⟨ht,he,hi⟩ := duration_valid F s
  let j := duration F s-1
  have hj : j+1=duration F s := by dsimp [j];omega
  rw [he,←hj] at hw
  have hx := hi j (by omega)
  have hr := (move_limits (s:=s) (t:=j) (v:=((run s j).pos.1+1,0))
    ⟨hx,by simp only;omega⟩).1 hw
  have hu := (run_budget s n).1
  have hv := (run_budget (run s n) (j+1-n)).2.1
  rw [←run_add,show n+(j+1-n)=j+1 by omega] at hv
  simp only [offset,hs,hd,hr.1,hr.2,Direction.horizontal,ite_true] at hu hv
  omega

#print axioms arrival_cost
#print axioms gap_cost
#print axioms peak_cost

end LangtonsAnt.FreshPieces.Fold
