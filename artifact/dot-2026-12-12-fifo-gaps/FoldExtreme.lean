import FoldResetSharp

/-!
# Rigidity at equality in the return budget

A returning excursion that uses the full gap allowance minus four
must both depart and return exactly two steps inside the gap.
The enclosing final arrivals are at its own cut and the immediately
preceding one; it cannot be paying for a more distant launch.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

variable {s : State} {X : Int} {a r t i B : Nat}

private theorem one_later (h : (run s t).dir=.east) :
    (run s (t+1)).pos.1=(run s t).pos.1 := by
  rw [run_succ]
  cases hc : (run s t).board (run s t).pos <;>
    simp [step,h,hc,turn,Direction.right,Direction.left,move]

theorem Gaps.extreme (g : Gaps s X B) (h : Final s X t)
    (hf : Flight s (X+i) a r) (ha : t≤a) (he : r-(a+1)+4=B) :
    ∃ v w, Final s (X+i-1) v ∧ Final s (X+i) w ∧
      v+2=a+1 ∧ r+2=w ∧ w=v+B := by
  obtain ⟨j,_,v,w,hv,hw,hv',hw',hb⟩ := g.enclosed h hf ha
  have hp := hf.positive
  have he' : v+1=a := by omega
  have hx := one_later hv.pose.2
  rw [he',hv.pose.1] at hx
  have hu : (run s (a+1)).pos=move (run s a).pos (run s (a+1)).dir := rfl
  rw [(crossing_pose hf.enter).2,move] at hu
  have hy := congrArg Prod.fst (hu.symm.trans (crossing_pose hf.enter).1)
  simp only at hy
  rw [show X+(i:Int)-1=X+j by omega,show X+(i:Int)=X+j+1 by omega]
  exact ⟨v,w,hv,hw,by omega,by omega,by omega⟩

private theorem repeated_x {T P : Nat} {v : Point} (h : HighwayFrom s T P v)
    (ht : T≤t) (k : Nat) :
    (run s (t+P*k)).pos.1=(run s t).pos.1+k*v.1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,(h _ (by omega)).1,ih,
      Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_assoc]

theorem Flight.pullback {T P : Nat} {v : Point} {k : Nat} (h : HighwayFrom s T P v)
    (ht : T≤a) (hf : Flight s (X+k*v.1) (a+P*k) (r+P*k)) : Flight s X a r := by
  obtain ⟨⟨ha,he⟩,hp,hg,hb⟩ := hf
  unfold East at ha he
  rw [repeated_x h ht] at ha
  rw [show a+P*k+1=a+1+P*k by omega,repeated_x h (by omega)] at he
  rw [repeated_x h (by omega)] at hb
  refine ⟨⟨?_,?_⟩,by omega,?_,by omega⟩
  · unfold East;omega
  · unfold East;omega
  intro j hj hj'
  have hu := hg (j+P*k) (by omega) (by omega)
  rw [repeated_x h (by omega)] at hu
  omega

#print axioms Gaps.extreme
#print axioms Flight.pullback

end LangtonsAnt.FreshPieces.Fold
