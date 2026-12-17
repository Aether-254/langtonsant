import BasinTailraceReport

/-!
# Incoming upper hubs and outgoing lower incidences

A low in column z has its peak one column to the east. In the
orientation of the turn rule its next low is in column w, one
column east when q=false and one west when q=true.
-/
namespace LangtonsAnt.Basin.Headgate
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Cove
open Weir Levee Sluice

variable {s : State} {q : Bool} {r x y z w : Int} {m n d u i j k t : Nat}

def Hub (s : State) (q : Bool) (r z : Int) (i : Nat) :=
  (run s i).pos.1=z+1+lead q ∧ rank s q i=r+3

def NextLow (q : Bool) (z w : Int) :=
  w=z+lead q-lead (!q)

def Pay (s : State) (q : Bool) (x r : Int) (m : Nat) (z : Int) (n : Nat) :=
  Credit n (fun i => Bonus s q x r m i ∧ Hub s q r z i)

theorem internal (e : Hub s q r z i) (a : NextLow q z w)
    (p : x≤z) (b : z<x+m) (v : x≤w) (d : w<x+m) : Cell s q x r m i := by
  unfold Hub at e
  unfold NextLow at a
  unfold Cell
  cases q <;> simp only [lead,Bool.not_true,Bool.not_false,Bool.false_eq_true,
    ite_false,ite_true] at a e <;> omega

theorem reach (a : Tip s q z (r-z)) (p : Touch s q (z+1) (r-z+1) i) :
    Via s q z (r-z) (!q) i ∨ Hub s q r z (i-1) := by
  have u := a.limits.1.mark
  have h := Gap.came s (p.pos a.limits.2.side)
  have l := axisParity_run s i
  rw [axisParity,p] at l
  rw [p] at h
  cases q <;> cases hd : (run s i).dir <;>
    simp [hd,weight,Mark,sign,lead,Direction.horizontal,move,Via,L,R,Touch,arm,leg,
      Hub,rank,height,Prod.ext_iff] at u h l ⊢ <;> omega

theorem feed (a : Tip s q z (r-z)) (n : NextLow q z w)
    (g : Hub s q r z (i+1)) (v : EvenLayer s q x r m i) :
    Touch s q (w+1) (r-w+1) i ∧ ¬Via s q w (r-w) q i := by
  have b := Jetty.next s q i
  have u := a.limits.1.mark
  have p := axisParity_run s (i+1)
  change ((run s (i+1)).pos.1+(run s (i+1)).pos.2+
    (if Gap.axis s (i+1) then 1 else 0))%2=axisParity s at p
  have d := Cove.pose s i
  unfold NextLow at n
  unfold Hub at g
  unfold Next at b
  unfold EvenLayer at v
  cases q <;> cases h : Gap.axis s (i+1) <;>
    simp only [Mark,rank,height,sign,h,lead,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      ite_false,ite_true,true_implies,false_implies,Via,L,R,Touch,arm,leg,Prod.ext_iff] at n u b g v p d ⊢ <;> omega

end LangtonsAnt.Basin.Headgate
