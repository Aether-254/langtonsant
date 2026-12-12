import MirrorCheck

namespace LangtonsAnt.Oblique.Mirror
open WidthTen

def Tape (X B : Int) (q : Board) (b : Nat) : Prop :=
  CellMask X B (fun p => !(q p)) b

theorem Tape.read {X B : Int} {q : Board} {b : Nat} {p : Point}
    (h : Tape X B q b) (hx : X ≤ p.1) (hl : B ≤ weight p) (hu : weight p ≤ B+10) :
    q p = !(b.testBit (11*(p.1-X).toNat + (weight p-B).toNat)) := by
  have he := h p hx hl hu
  rw [← he]
  simp

theorem Tape.west {X B : Int} {q : Board} {b : Nat} {p : Point}
    (h : Tape X B q b) (hx : p.1 < X) : Tape X B (flip q p) b := by
  intro r hr hl hu
  dsimp only
  rw [flip_other _ (by intro he; subst r; omega)]
  exact h r hr hl hu

theorem Tape.flip_at {X B : Int} {q : Board} {b : Nat} {p : Point}
    (h : Tape X B q b) (hx : X ≤ p.1) (hl : B ≤ weight p) (hu : weight p ≤ B+10) :
    Tape X B (flip q p) (b ^^^ (1 <<< (11*(p.1-X).toNat + (weight p-B).toNat))) := by
  have he : (fun r => !(flip q p r)) = flip (fun r => !(q r)) p := by
    funext r
    by_cases e : r = p
    · subst r; simp
    · simp [flip_other _ e]
  unfold Tape at *
  rw [he,Nat.shiftLeft_eq,Nat.one_mul]
  exact h.flip_at hx hl hu

theorem Tape.move {X Y B : Int} {q : Board} {b : Nat}
    (h : Tape X B q b) (hx : X ≤ Y) : Tape Y B q (b >>> (11*(Y-X).toNat)) :=
  WidthTen.CellMask.shift h hx

theorem keep_column {X B : Int} {q : Board} {a : Nat} {p : Point}
    (h : ColMask X B q a) (hx : p.1 ≠ X) : ColMask X B (flip q p) a := by
  intro r hr hl hu
  rw [flip_other _ (by intro he; subst r; omega)]
  exact h r hr hl hu

def hor (east : Bool) : Direction := if east then .east else .west
def vert (up : Bool) : Direction := if up then .north else .south

private theorem horizontal_turn (c e : Bool) :
    turn (!c) (hor e) = vert (c != e) := by cases c <;> cases e <;> rfl
private theorem vertical_turn (c u : Bool) :
    turn (!c) (vert u) = hor (c == u) := by cases c <;> cases u <;> rfl

theorem outside_iff (H : Nat) : outside H = true ↔ H = 0 ∨ 11 < H := by
  simp only [outside,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  omega

theorem shift_eq {n : Nat} (hn : 0 < n) (u : Bool) :
    (shift n u : Int) = (n:Int) + (if u then 1 else -1) := by
  cases u <;> simp [shift] <;> omega

theorem move_x (p : Point) (d : Direction) : (move p d).1 = p.1 + dx d := by
  cases d <;> simp [move,dx] <;> omega

theorem move_weight (p : Point) (d : Direction) : weight (move p d) = weight p + dy d := by
  cases d <;> simp [move,weight,dy] <;> omega

def cell (x h : Nat) := 11*(x-1)+h-1
def rises (b x h : Nat) (e : Bool) := b.testBit (cell x h) != e
def middle (b x h : Nat) (e : Bool) := shift h (rises b x h e)
def leaves (b x h : Nat) (e : Bool) :=
  b.testBit (cell x (middle b x h e)) == rises b x h e
def writes (b x h : Nat) (e : Bool) :=
  b ^^^ (1 <<< cell x h) ^^^ (1 <<< cell x (middle b x h e))

structure Tracks (X B : Int) (s : State) (b x h : Nat) (e : Bool) : Prop where
  tape : Tape (X+1) B s.board b
  xpos : s.pos.1 = X+x
  height : weight s.pos-B = (h:Int)-1
  facing : s.dir = hor e

/-- One horizontal-to-horizontal pair, accurate even at the wall. Only
the first read requires h to be in range. The second read and both
resulting flips are justified if the intermediate height is in range. -/
theorem Tracks.pair {X B : Int} {s : State} {b x h : Nat} {e : Bool}
    (ht : Tracks X B s b x h e) (hx : 0 < x) (hh : ¬outside h = true) :
    let m := middle b x h e
    let r := leaves b x h e
    (step s).pos.1 = X+x ∧ weight (step s).pos-B = (m:Int)-1 ∧
    (¬outside m = true →
      Tracks X B (step (step s)) (writes b x h e) (shift x r) (shift m r) r) := by
  let u := rises b x h e
  let m := middle b x h e
  let r := leaves b x h e
  let t := step s
  have h₀ := ht.xpos
  have h₁ := ht.height
  rw [outside_iff] at hh
  have hp : X+1 ≤ s.pos.1 := by omega
  have hl : B ≤ weight s.pos := by omega
  have hu : weight s.pos ≤ B+10 := by omega
  have hi : 11*(s.pos.1-(X+1)).toNat + (weight s.pos-B).toNat = cell x h := by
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
  have hv : t.board t.pos = !(b.testBit (cell x m)) := by
    change flip s.board s.pos t.pos = _
    rw [flip_other _ hne,ht.tape.read hp' hl' hu',hj]
  have he : (step t).dir = hor r := by
    change turn (t.board t.pos) t.dir = _
    rw [hv,hd,vertical_turn]
    rfl
  refine ⟨?_,?_,?_,he⟩
  · have hflip := ht.tape.flip_at hp hl hu
    rw [hi] at hflip
    have hflip' := hflip.flip_at hp' hl' hu'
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
end LangtonsAnt.Oblique.Mirror
