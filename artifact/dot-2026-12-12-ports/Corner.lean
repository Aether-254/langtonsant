import BP163TightStrip

/-!
# Sharp restrictions on virgin record crossings

Take an ant approaching a new east column while staying above a fixed
diagonal floor. Its first entry cannot be at relative height 2 if a
four-column corner just before the cut was initially white. In the other
direction, with a fixed diagonal ceiling, the first entry into a new south
row cannot have depth 1 or 3 under the analogous six-row condition.
The axis hypothesis is automatic for every confined span-ten trajectory.

Only a tiny triangular corner is stored. Motion outside the triangle and
short of the record line is completely unrestricted; any re-entry with
the correct axis is admitted. The finite checks below are kernel proofs.
-/

namespace LangtonsAnt.WhiteBarrier.RecordCorner

/-- false = a new east record; true = a new south record. -/
def coord (u : Bool) (p : Point) : Int := if u then -p.2 else p.1
def depth (u : Bool) (B : Int) (p : Point) : Int :=
  if u then B - weight p else weight p - B
def span (u : Bool) : Int := if u then 6 else 4
def threshold (u : Bool) : Int := if u then 5 else 4
def launch (u : Bool) : Direction := if u then .east else .south
def dc (u : Bool) (d : Direction) : Int :=
  if u then match d with | .south => 1 | .north => -1 | _ => 0 else dx d
def dh (u : Bool) (d : Direction) : Int := if u then -dy d else dy d

private theorem move_coord (u : Bool) (p : Point) (d : Direction) :
    coord u (move p d) = coord u p + dc u d := by
  cases u <;> cases d <;> simp [coord, move, dc, dx] <;> omega

private theorem move_depth (u : Bool) (B : Int) (p : Point) (d : Direction) :
    depth u B (move p d) = depth u B p + dh u d := by
  cases u <;> simp [depth, move_y, dh] <;> omega

/-- x is signed distance from the record line (negative inside the corner).
h is depth measured inwards from the diagonal wall. -/
def checkCorner (u : Bool) (good : Nat → Bool) :
    Nat → Nat → Int → Int → Direction → Bool
  | 0, _, _, _, _ => false
  | fuel+1, b, x, h, d =>
    if h < 0 then true
    else if 0 ≤ x then decide (threshold u ≤ h)
    else if x + span u < h then good b
    else
      let j := idx (-x-1) h
      let e := turn (b.testBit j) d
      checkCorner u good fuel (b ^^^ 2^j) (x + dc u e) (h + dh u e) e

def masks : Bool → List Nat
  | false => [0x0, 0x40008, 0x1000000000008, 0x1000100020008,
      0x1000200000000, 0x1000200040008, 0x1000300020000, 0x1000300060008]
  | true => [
    0x0, 0x100020, 0x400180020, 0x4000000000020, 0x4000400080020, 0x4000800000000,
    0x4000800100020, 0x4000c00180020, 0x10005000200080020, 0x10006000000000020,
    0x10006000400080020, 0x10006000800000000, 0x10006000800100020, 0x10006000c00180020,
    0x100000000000000000020, 0x100000000000400080020, 0x100000000000800000000,
    0x100000000000800100020, 0x100000000000c00180020, 0x100000001000600080020,
    0x100000001000e00180020, 0x100000004000800000020, 0x100000004000c00080020,
    0x100000005000e00080020, 0x100010000000000080020, 0x100010000000800180020,
    0x100010001000200080020, 0x100010002000000000020, 0x100010002000400080020,
    0x100010002000800000000, 0x100010002000800100020, 0x100010002000c00180020,
    0x100010004000800080020, 0x100010005000a00080020, 0x100010006000800000020,
    0x100010006000c00080020, 0x100010007000e00080020, 0x100020000000000000000,
    0x100020000000000100020, 0x100020000000400180020, 0x100020004000000000020,
    0x100020004000400080020, 0x100020004000800000000, 0x100020004000800100020,
    0x100020004000c00180020, 0x100030005000200080020, 0x100030006000000000020,
    0x100030006000400080020, 0x100030006000800000000, 0x100030006000800100020,
    0x100030006000c00180020]

def launches (u : Bool) : List Int := if u then [0,2,4] else [1,3]

def closedCorner (u : Bool) : Bool :=
  (masks u).all fun b => (launches u).all fun h =>
    checkCorner u (masks u).contains 32 b (h - span u) h (launch u)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem masks_closed (u : Bool) : closedCorner u = true := by
  cases u <;> decide +kernel

def Inside (u : Bool) (X B : Int) (p : Point) : Prop :=
  coord u p < X ∧ 0 ≤ depth u B p ∧ depth u B p ≤ coord u p - X + span u

def index (u : Bool) (X B : Int) (p : Point) : Nat :=
  idx (-(coord u p-X)-1) (depth u B p)

def Same (u : Bool) (X B : Int) (board : Board) (b : Nat) : Prop :=
  ∀ p, Inside u X B p → board p = b.testBit (index u X B p)

private theorem index_inj {u : Bool} {X B : Int} {p q : Point}
    (hp : Inside u X B p) (hq : Inside u X B q)
    (he : index u X B p = index u X B q) : p = q := by
  cases u <;> simp only [Inside,index,idx,coord,depth,weight,span,
    Bool.false_eq_true, ↓reduceIte] at hp hq he <;> apply Prod.ext <;> omega

private theorem same_flip {u : Bool} {X B : Int} {board : Board} {b : Nat} {p : Point}
    (ha : Same u X B board b) (hp : Inside u X B p) :
    Same u X B (flip board p) (b ^^^ 2 ^ index u X B p) := by
  intro q hq
  rw [Nat.testBit_xor, Nat.testBit_two_pow, ← ha q hq]
  by_cases h : q = p
  · subst q
    simp
  · simp [flip_other _ h, show index u X B p ≠ index u X B q from
      fun he => h (index_inj hp hq he).symm]

def Inv (u : Bool) (X B : Int) (s : State) : Prop :=
  ∃ b fuel, Same u X B s.board b ∧
    checkCorner u (masks u).contains fuel b (coord u s.pos-X) (depth u B s.pos) s.dir = true

private theorem inv_next {u : Bool} {X B : Int} {s : State}
    (ha : (B+1)%2 = axisParity s) (hc : coord u s.pos < X)
    (hn : 0 ≤ depth u B s.pos) (hn' : 0 ≤ depth u B (step s).pos)
    (hi : Inv u X B s) : Inv u X B (step s) := by
  obtain ⟨b,f,hs,hcheck⟩ := hi
  cases f with
  | zero => contradiction
  | succ f =>
    rw [checkCorner, ite_eq_right (by omega), ite_eq_right (by omega)] at hcheck
    by_cases hfar : coord u s.pos-X+span u < depth u B s.pos
    · rw [ite_eq_left hfar] at hcheck
      have hsame : Same u X B (step s).board b := by
        intro p hp
        have hne : p ≠ s.pos := by intro he; rw [he] at hp; have := hp.2.2; omega
        change flip s.board s.pos p = _
        rw [flip_other _ hne, hs p hp]
      have hmove : (step s).pos = move s.pos (step s).dir := rfl
      have hx : coord u (step s).pos = coord u s.pos + dc u (step s).dir := by
        rw [hmove, move_coord]
      have hy : depth u B (step s).pos = depth u B s.pos + dh u (step s).dir := by
        rw [hmove, move_depth]
      have hineq : -1 ≤ dh u (step s).dir - dc u (step s).dir := by
        cases u <;> cases (step s).dir <;> decide
      by_cases hfar' : coord u (step s).pos-X+span u < depth u B (step s).pos
      · refine ⟨b,1,hsame,?_⟩
        have hle : threshold u ≤ span u := by cases u <;> decide
        rw [checkCorner, ite_eq_right (by omega)]
        split
        · exact decide_eq_true (by omega)
        · exact hcheck
      · have he : depth u B (step s).pos = coord u (step s).pos-X+span u := by omega
        have hd : (step s).dir = launch u := by
          have h : dh u (step s).dir - dc u (step s).dir = -1 := by omega
          cases u <;> cases hv : (step s).dir <;> rw [hv] at h <;>
            first | rfl | contradiction
        have heast : coord u (step s).pos < X := by
          rw [hd, show dc u (launch u) = 0 by cases u <;> rfl] at hx
          omega
        have haxis := ha.trans (axisParity_step s).symm
        have hlist : depth u B (step s).pos ∈ launches u := by
          unfold axisParity at haxis
          rw [hd] at haxis
          cases u <;> simp [launches,launch,span,depth,Direction.horizontal] at he haxis hn' ⊢ <;>
            omega
        have hcl := masks_closed u
        simp only [closedCorner,List.all_eq_true] at hcl
        refine ⟨b,32,hsame,?_⟩
        rw [hd, show coord u (step s).pos-X = depth u B (step s).pos - span u by omega]
        exact hcl b (by simpa using hcheck) _ hlist
    · rw [ite_eq_right hfar] at hcheck
      have hp : Inside u X B s.pos := ⟨hc,hn,by omega⟩
      refine ⟨_,f,same_flip hs hp,?_⟩
      simp only [step, move_coord, move_depth, hs _ hp, index]
      rw [show ∀ a b c : Int, a + b - c = a - c + b from by intros; omega]
      exact hcheck

theorem record_bound (s : State) (u : Bool) (X B : Int)
    (ha : (B+1)%2 = axisParity s) (hstart : coord u s.pos < X - span u)
    (hw : ∀ p, Inside u X B p → s.board p = false)
    (t : Nat) (hline : X ≤ coord u (run s t).pos)
    (hf : ∀ j, j < t → coord u (run s j).pos < X)
    (hh : ∀ j, j ≤ t → 0 ≤ depth u B (run s j).pos) :
    threshold u ≤ depth u B (run s t).pos := by
  have hi : ∀ j, j ≤ t → Inv u X B (run s j) := by
    intro j hj
    induction j with
    | zero =>
      rw [run_zero]
      refine ⟨0,1,?_,?_⟩
      · intro p hp
        simp [hw p hp]
      · have hh0 := hh 0 (Nat.zero_le _)
        rw [run_zero] at hh0
        have hpos : 0 < span u := by cases u <;> decide
        rw [checkCorner, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        cases u <;> decide +kernel
    | succ j ih =>
      exact inv_next (ha.trans (axisParity_run s j).symm) (hf j hj) (hh j (by omega))
        (hh (j+1) hj) (ih (by omega))
  obtain ⟨_,f,_,hc⟩ := hi t (Nat.le_refl _)
  cases f with
  | zero => contradiction
  | succ f =>
    have := hh t (Nat.le_refl _)
    rw [checkCorner, ite_eq_right (by omega), ite_eq_left (by omega)] at hc
    exact of_decide_eq_true hc

end LangtonsAnt.WhiteBarrier.RecordCorner
