import BasinWeirStripe

/-!
# Two lower junctions at a high site

The low tip is (x,y); the high site is (x+1,y+1). The left
junction is sampled at arm and the right junction at leg.
In contrast to a junction, white at the high site uses both
lower incidences or neither. Black uses exactly one.
-/
namespace LangtonsAnt.Basin.Weir
open Grid Cone Cape Pier Jetty Buoy

def L (s : State) (q : Bool) (x y : Int) (i : Nat) :=
  Touch s q x (y+1) (arm q i)

def R (s : State) (q : Bool) (x y : Int) (i : Nat) :=
  Touch s q (x+1) y (leg q i)

variable {s : State} {q : Bool} {x y : Int} {i k j : Nat}

theorem route (hm : Mark s q x y) (ht : Touch s q (x+1) (y+1) i) (hi : 0<i) :
    if readColor s i then
      (L s q x y i ∧ ¬R s q x y i) ∨ (¬L s q x y i ∧ R s q x y i)
    else (L s q x y i ↔ R s q x y i) := by
  have hp : (run s i).pos=(x+1,sign q (y+1)) := ht
  let d := (run s i).dir
  have hin : move (run s (i-1)).pos d=(x+1,sign q (y+1)) := (Gap.came s hi).symm.trans hp
  have hout : (run s (i+1)).pos=move (x+1,sign q (y+1)) (turn (readColor s i) d) :=
    congrArg (fun p => move p (turn (readColor s i) d)) hp
  have hh : (x+1+sign q (y+1)+(if d.horizontal then 1 else 0))%2=axisParity s := by
    have := axisParity_run s i
    rw [axisParity,hp] at this
    exact this
  cases q <;> simp only [L,R,Touch,arm,leg,Bool.false_eq_true,ite_false,ite_true,hout] <;>
    cases hd : d <;> cases hc : readColor s i <;>
    simp [hd,Mark,sign,turn,Direction.left,Direction.right,Direction.horizontal,
      move,Prod.ext_iff] at hin hm hh ⊢ <;> omega

theorem clear_turn (a : Tip s q x y) (h : Touch s q (x+1) (y+1) i)
    (l : L s q x y i) (r : R s q x y i) : readColor s i=false := by
  have d := route a.limits.1.mark h (h.pos a.limits.2.side)
  cases e : readColor s i
  · rfl
  rw [e] at d
  rcases d with ⟨_,u⟩|⟨u,_⟩
  · exact False.elim (u r)
  exact False.elim (u l)

end LangtonsAnt.Basin.Weir
