import RampCheck
import WallScene

/-! Physical semantics for 13-bit suffixes. Column zero remains 11 bits;
it is never read or changed by a positive-column pair. -/
namespace LangtonsAnt.Oblique.Ramp
open WidthTen Mirror
open Wall (ink upBit outBit)

def Tape (o : Bool) (X B : Int) (q : Board) (b : Nat) : Prop :=
  ∀ p : Point, X ≤ p.1 → B ≤ weight p → weight p ≤ B+12 →
    q p = ink o (b.testBit (13*(p.1-X).toNat + (weight p-B).toNat))

variable {o : Bool} {X B : Int} {q : Board} {b : Nat} {p : Point}

theorem Tape.read (t : Tape o X B q b) (hx : X ≤ p.1)
    (hl : B ≤ weight p) (hu : weight p ≤ B+12) :
    q p = ink o (b.testBit (13*(p.1-X).toNat + (weight p-B).toNat)) := t p hx hl hu

theorem Tape.west (t : Tape o X B q b) (hx : p.1 < X) : Tape o X B (flip q p) b := by
  intro r hr hl hu
  rw [flip_other _ (by intro he; subst r; omega)]
  exact t r hr hl hu

theorem Tape.write (t : Tape o X B q b) (hx : X ≤ p.1)
    (hl : B ≤ weight p) (hu : weight p ≤ B+12) :
    Tape o X B (flip q p) (b ^^^ (1 <<< (13*(p.1-X).toNat + (weight p-B).toNat))) := by
  intro r hr hlo hhi
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases he : r = p
  · subst r
    cases o <;> simp [t p hx hl hu,ink]
  · have hn : 13*(p.1-X).toNat + (weight p-B).toNat ≠
        13*(r.1-X).toNat + (weight r-B).toNat := by
      intro h
      apply he
      unfold weight at *
      apply Prod.ext <;> omega
    simp [flip_other _ he,hn,t r hr hlo hhi]

theorem Tape.move {Y : Int} (t : Tape o X B q b) (hx : X ≤ Y) :
    Tape o Y B q (b >>> (13*(Y-X).toNat)) := by
  intro r hr hlo hhi
  rw [Nat.testBit_shiftRight,t r (by omega) hlo hhi]
  congr 2
  omega

def offTape (h : Nat) := h == 0 || decide (13 < h)
theorem offTape_iff (h : Nat) : offTape h = true ↔ h = 0 ∨ 13 < h := by
  simp only [offTape,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]

def cell (x h : Nat) := 13*(x-1)+h-1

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

structure Tracks (o : Bool) (X B : Int) (s : State) (b x h : Nat) (e : Bool) : Prop where
  tape : Tape o (X+1) B s.board b
  xpos : s.pos.1 = X+x
  height : weight s.pos-B = (h:Int)-1
  facing : s.dir = hor e

/-- One horizontal-to-horizontal pair, accurate even at the wall. Only
the first read requires h to be in range. The second read and both
resulting flips are justified if the intermediate height is in range. -/
theorem Tracks.pair {o : Bool} {X B : Int} {s : State} {b x h : Nat} {e : Bool}
    (ht : Tracks o X B s b x h e) (hx : 0 < x) (hh : ¬offTape h = true) :
    let m := mid o b x h e
    let r := out o b x h e
    (step s).pos.1 = X+x ∧ weight (step s).pos-B = (m:Int)-1 ∧
    (¬offTape m = true →
      Tracks o X B (step (step s)) (bits o b x h e) (shift x r) (shift m r) r) := by
  let u := up o b x h e
  let m := mid o b x h e
  let r := out o b x h e
  let t := step s
  have h₀ := ht.xpos
  have h₁ := ht.height
  rw [offTape_iff] at hh
  have hp : X+1 ≤ s.pos.1 := by omega
  have hl : B ≤ weight s.pos := by omega
  have hu : weight s.pos ≤ B+12 := by omega
  have hi : 13*(s.pos.1-(X+1)).toNat + (weight s.pos-B).toNat = cell x h := by
    unfold cell; omega
  have hc := ht.tape.read hp hl hu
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
  change ¬offTape m = true at hg
  rw [offTape_iff] at hg
  have hne : t.pos ≠ s.pos := by
    intro hq
    rw [hq] at ht₁
    split at hm <;> omega
  have hp' : X+1 ≤ t.pos.1 := by omega
  have hl' : B ≤ weight t.pos := by omega
  have hu' : weight t.pos ≤ B+12 := by omega
  have hj : 13*(t.pos.1-(X+1)).toNat + (weight t.pos-B).toNat = cell x m := by
    unfold cell; omega
  have hv : t.board t.pos = ink o (b.testBit (cell x m)) := by
    change flip s.board s.pos t.pos = _
    rw [flip_other _ hne,ht.tape.read hp' hl' hu',hj]
  have he : (step t).dir = hor r := by
    change turn (t.board t.pos) t.dir = _
    rw [hv,hd,vertical_turn]
    rfl
  refine ⟨?_,?_,?_,he⟩
  · have hflip := ht.tape.write hp hl hu
    rw [hi] at hflip
    have hflip' := hflip.write hp' hl' hu'
    rw [hj] at hflip'
    exact hflip'
  · change (move t.pos (step t).dir).1 = X+↑(shift x r)
    rw [move_x,he,ht₀,shift_eq hx,show dx (hor r) = if r then 1 else -1 by cases r <;> rfl]
    omega
  · change weight (move t.pos (step t).dir)-B = (shift m r:Int)-1
    rw [move_weight,he,shift_eq (by omega : 0 < m),
      show dy (hor r) = if r then 1 else -1 by cases r <;> rfl]
    omega


#print axioms Tracks.pair
end LangtonsAnt.Oblique.Ramp
