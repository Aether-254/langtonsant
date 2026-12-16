import BasinPierLift

/-!
# A fresh junction with at-most-once lower neighbors

On white there is exactly one low attachment: bottom-to-right or
top-to-left. A black could join the two low neighbors in principle,
but then the first white visit would have consumed one already.
The only black route left joins the two high neighbors.
-/
namespace LangtonsAnt.Basin.Pier
open Grid Cone Cape

structure Station (s : State) (q : Bool) (x y : Int) : Prop where
  side : s.pos.1<x
  clear : Clear s x
  mark : Mark s q x y
  low : Once s q x y
  west : Once s q (x-1) (y+1)

def South (s : State) (q : Bool) (x y : Int) (i : Nat) :=
  Touch s q x y (arm q i)

def West (s : State) (q : Bool) (x y : Int) (i : Nat) :=
  Touch s q (x-1) (y+1) (leg q i)

def North (s : State) (q : Bool) (x y : Int) (i : Nat) :=
  Touch s q x (y+2) (arm q i)

def Right (s : State) (q : Bool) (x y : Int) (i : Nat) :=
  Touch s q (x+1) (y+1) (leg q i)

variable {s : State} {q b : Bool} {x y : Int} {i j : Nat}

theorem route (hm : Mark s q x y) (ht : Touch s q x (y+1) i) (hi : 0<i) :
    (if readColor s i then
      (South s q x y i ∧ West s q x y i) ∨ (North s q x y i ∧ Right s q x y i)
    else (South s q x y i ∧ Right s q x y i) ∨ (North s q x y i ∧ West s q x y i)) := by
  have hp : (run s i).pos=(x,sign q (y+1)) := ht
  let d := (run s i).dir
  have hin : move (run s (i-1)).pos d=(x,sign q (y+1)) := (Gap.came s hi).symm.trans hp
  have hout : (run s (i+1)).pos=move (x,sign q (y+1)) (turn (readColor s i) d) :=
    congrArg (fun p => move p (turn (readColor s i) d)) hp
  have hh : (x+sign q (y+1)+(if d.horizontal then 1 else 0))%2=axisParity s := by
    have := axisParity_run s i
    rw [axisParity,hp] at this
    exact this
  cases q <;> simp only [South,West,Right,North,Touch,arm,leg,Bool.false_eq_true,ite_false,ite_true,hout] <;>
    cases hd : d <;> cases hc : readColor s i <;>
    simp [hd,Mark,sign,turn,Direction.left,Direction.right,Direction.horizontal,
      move,Prod.ext_iff] at hin hm hh ⊢ <;> omega

theorem Station.white (h : Station s q x y) (hi : Hit s q x y i false) :
    (South s q x y i ∧ Right s q x y i) ∨ (North s q x y i ∧ West s q x y i) := by
  have u := route h.mark hi.here (hi.here.pos h.side)
  rwa [hi.color] at u

theorem Station.black (h : Station s q x y) (hi : Hit s q x y i true) :
    North s q x y i ∧ Right s q x y i := by
  have u := route h.mark hi.here (hi.here.pos h.side)
  rw [hi.color] at u
  rcases u with ⟨a,_⟩|k
  · have he := (elbow h.side h.clear h.mark h.low h.west (hi.here.pos h.side) hi.here a).1
    rw [hi.color] at he
    contradiction
  exact k

theorem South.no_north (a : South s q x y i) (c : North s q x y i) : False := by
  have := congrArg Prod.snd ((show (run s (arm q i)).pos=(x,sign q y) from a).symm.trans c)
  cases q <;> simp [sign] at this <;> omega

theorem West.no_right (a : West s q x y i) (c : Right s q x y i) : False := by
  have := congrArg Prod.fst ((show (run s (leg q i)).pos=(x-1,sign q (y+1)) from a).symm.trans c)
  dsimp at this
  omega

theorem Station.ports (h : Station s q x y) (ht : Touch s q x (y+1) i) :
    (readColor s i=false ↔ South s q x y i ∨ West s q x y i) ∧
    ¬(South s q x y i ∧ West s q x y i) := by
  cases hc : readColor s i with
  | false =>
    rcases h.white ⟨ht,hc⟩ with ⟨a,c⟩ | ⟨a,c⟩
    · exact ⟨iff_of_true rfl (.inl a),fun u => u.2.no_right c⟩
    exact ⟨iff_of_true rfl (.inr c),fun u => u.1.no_north a⟩
  | true =>
    have k := h.black ⟨ht,hc⟩
    exact ⟨iff_of_false (by decide) (fun u => u.elim (·.no_north k.1) (·.no_right k.2)),
      fun u => u.1.no_north k.1⟩

end LangtonsAnt.Basin.Pier
