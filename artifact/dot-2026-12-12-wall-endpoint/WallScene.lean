import WallCheck
import MirrorStable

/-! A uniform two-step semantics for both chiralities. -/
namespace LangtonsAnt.Oblique.Wall
open WidthTen Mirror

def ink (o c : Bool) := if o then !c else c
def coded (o : Bool) (q : Board) : Board := fun p => ink o (q p)

private theorem decode {o : Bool} {X B : Int} {q : Board} {b : Nat} {p : Point}
    (h : CellMask X B (coded o q) b) (hx : X ≤ p.1)
    (hl : B ≤ weight p) (hu : weight p ≤ B+10) :
    q p = ink o (b.testBit (11*(p.1-X).toNat + (weight p-B).toNat)) := by
  rw [← h p hx hl hu]
  cases o <;> simp [coded,ink]

private theorem toggle {o : Bool} {X B : Int} {q : Board} {b : Nat} {p : Point}
    (h : CellMask X B (coded o q) b) (hx : X ≤ p.1)
    (hl : B ≤ weight p) (hu : weight p ≤ B+10) :
    CellMask X B (coded o (flip q p)) (b ^^^ (1 <<< (11*(p.1-X).toNat + (weight p-B).toNat))) := by
  cases o
  · rw [Nat.shiftLeft_eq,Nat.one_mul]
    exact (show CellMask X B q b from h).flip_at hx hl hu
  · exact (show Tape X B q b from h).flip_at hx hl hu

private theorem horizontal_turn (o c e : Bool) :
    turn (ink o c) (hor e) = vert (upBit o c e) := by
  cases o <;> cases c <;> cases e <;> rfl
private theorem vertical_turn (o c u : Bool) :
    turn (ink o c) (vert u) = hor (outBit o c u) := by
  cases o <;> cases c <;> cases u <;> rfl

def up (o : Bool) (b x h : Nat) (e : Bool) := upBit o (b.testBit (cell x h)) e
def mid (o : Bool) (b x h : Nat) (e : Bool) := shift h (up o b x h e)
def out (o : Bool) (b x h : Nat) (e : Bool) :=
  outBit o (b.testBit (cell x (mid o b x h e))) (up o b x h e)
def bits (o : Bool) (b x h : Nat) (e : Bool) :=
  b ^^^ (1 <<< cell x h) ^^^ (1 <<< cell x (mid o b x h e))

structure Scene (o : Bool) (X B : Int) (s : State) (b x h : Nat) (e : Bool) : Prop where
  tape : CellMask (X+1) B (coded o s.board) b
  xpos : s.pos.1 = X+x
  height : weight s.pos-B = (h:Int)-1
  facing : s.dir = hor e

/-- One horizontal-to-horizontal pair, accurate even at the wall. Only
the first read requires h to be in range. The second read and both
resulting flips are justified if the intermediate height is in range. -/
theorem Scene.pair {o : Bool} {X B : Int} {s : State} {b x h : Nat} {e : Bool}
    (ht : Scene o X B s b x h e) (hx : 0 < x) (hh : ¬outside h = true) :
    let m := mid o b x h e
    let r := out o b x h e
    (step s).pos.1 = X+x ∧ weight (step s).pos-B = (m:Int)-1 ∧
    (¬outside m = true →
      Scene o X B (step (step s)) (bits o b x h e) (shift x r) (shift m r) r) := by
  let u := up o b x h e
  let m := mid o b x h e
  let r := out o b x h e
  let t := step s
  have h₀ := ht.xpos
  have h₁ := ht.height
  rw [outside_iff] at hh
  have hp : X+1 ≤ s.pos.1 := by omega
  have hl : B ≤ weight s.pos := by omega
  have hu : weight s.pos ≤ B+10 := by omega
  have hi : 11*(s.pos.1-(X+1)).toNat + (weight s.pos-B).toNat = cell x h := by
    unfold cell; omega
  have hc := decode ht.tape hp hl hu
  rw [hi] at hc
  have hd : t.dir = vert u := by
    change turn (s.board s.pos) s.dir = _
    rw [hc,ht.facing,horizontal_turn]
    rfl
  have ht₀ : t.pos.1 = X+x := by
    change (move s.pos t.dir).1 = X+x
    rw [move_x,hd,h₀,show dx (vert u) = 0 by cases u <;> rfl,Int.add_zero]
  have hm : (m:Int) = h + (if u then 1 else -1 : Int) := shift_eq (by omega) u
  have ht₁ : weight t.pos-B = (m:Int)-1 := by
    change weight (move s.pos t.dir)-B = _
    rw [move_weight,hd,show dy (vert u) = if u then 1 else -1 by cases u <;> rfl]
    omega
  refine ⟨ht₀,ht₁,?_⟩
  intro hg
  change ¬outside m = true at hg
  rw [outside_iff] at hg
  have hne : t.pos ≠ s.pos := by
    intro hq
    rw [hq] at ht₁
    split at hm <;> omega
  have hp' : X+1 ≤ t.pos.1 := by omega
  have hl' : B ≤ weight t.pos := by omega
  have hu' : weight t.pos ≤ B+10 := by omega
  have hj : 11*(t.pos.1-(X+1)).toNat + (weight t.pos-B).toNat = cell x m := by
    unfold cell; omega
  have hv : t.board t.pos = ink o (b.testBit (cell x m)) := by
    change flip s.board s.pos t.pos = _
    rw [flip_other _ hne,decode ht.tape hp' hl' hu',hj]
  have he : (step t).dir = hor r := by
    change turn (t.board t.pos) t.dir = _
    rw [hv,hd,vertical_turn]
    rfl
  refine ⟨?_,?_,?_,he⟩
  · have hflip := toggle ht.tape hp hl hu
    rw [hi] at hflip
    have hflip' := toggle hflip hp' hl' hu'
    rw [hj] at hflip'
    exact hflip'
  · change (move t.pos (step t).dir).1 = X+↑(shift x r)
    rw [move_x,he,ht₀,shift_eq hx,show dx (hor r) = if r then 1 else -1 by cases r <;> rfl]
    omega
  · change weight (move t.pos (step t).dir)-B = (shift m r:Int)-1
    rw [move_weight,he,shift_eq (by omega : 0 < m),
      show dy (hor r) = if r then 1 else -1 by cases r <;> rfl]
    omega


#print axioms Scene.pair
end LangtonsAnt.Oblique.Wall
