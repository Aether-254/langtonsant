import WallScene

/-!
At the first upper exit in columns 7 or 8, retain two untouched rows
above the original 11-row tape. The continuation is checked only on
columns 1..9. Leaving the patch or running out of fuel proves nothing.
All coordinates in this file are one-based (as in Wall.Scene).
-/
namespace LangtonsAnt.Oblique.Fascia
open WidthTen Wall

def address (x h : Int) : Nat :=
  if h ≤ 11 then 11*(x-1).toNat + (h-1).toNat
  else 99 + 2*(x-1).toNat + (h-12).toNat

def radius (dark : Bool) : Nat := if dark then 5 else 6

def blocked (dark : Bool) (x h : Int) : Prop :=
  (x ≤ radius dark ∧ (h < 1 ∨ 11 < h)) ∨ (dark = true ∧ x = 6 ∧ 12 < h) ∨ 13 < h

instance (dark : Bool) (x h : Int) : Decidable (blocked dark x h) := by
  unfold blocked; infer_instance

/-- Column zero may certify a violation, but must never be read. -/
def follow (dark : Bool) : Nat → Nat → Int → Int → Direction → Bool
  | 0, _, _, _, _ => false
  | n+1, b, x, h, d =>
    if x < 0 ∨ 9 < x then false
    else if blocked dark x h then true
    else if x < 1 ∨ h < 1 then false
    else
      let j := address x h
      let e := turn (b.testBit j) d
      follow dark n (b ^^^ 2^j) (x + dx e) (h + dy e) e

def contact (b x h m : Nat) : Bool :=
  decide (x ≤ 6) ||
    (m == 12 && follow false 25 ((b ^^^ (1 <<< Mirror.cell x h)) % 2^99) x 12 .north)

def test : Nat → Nat → Nat → Nat → Bool → Bool
  | k,b,x,h,e =>
    if Mirror.outside h then false
    else if x == 0 then true
    else match k with
    | 0 => true
    | k+1 =>
      let a := 11*(x-1)
      let i := a+h-1
      let u := upBit false (b.testBit i) e
      let m := Mirror.shift h u
      if Mirror.outside m then contact b x h m
      else
        let j := a+m-1
        let r := outBit false (b.testBit j) u
        test k (b ^^^ (1 <<< i) ^^^ (1 <<< j)) (Mirror.shift x r) (Mirror.shift m r) r

def checkLane (k b id y : Nat) := id == 0 || test k b 1 (y+1) true

def check (k : Nat) (r : Row) : Bool :=
  checkLane k r.z r.l.e2 2 && checkLane k r.z r.l.e4 4 &&
  checkLane k r.z r.l.e6 6 && checkLane k r.z r.l.e8 8 &&
  checkLane k r.z r.l.e10 10

def Safe (k : Nat) (D : Row → Prop) : Prop :=
  ∀ r, D r → ∀ y ∈ launches, r.l.east y ≠ 0 → test k r.z 1 (y.toNat+1) true = true

private theorem lane {k b id d : Nat} {dict : Nat → Slot} {y : Int}
    (hz : readLane d dict 0 = 0) (ht : checkLane k b id y.toNat = true)
    (hn : readLane d dict id ≠ 0) : test k b 1 (y.toNat+1) true = true := by
  simp only [checkLane, Bool.or_eq_true, beq_iff_eq] at ht
  exact ht.resolve_left (fun he => hn (he.symm ▸ hz))

theorem sound {k n w d : Nat} {table : Nat → PackedBlock} {dict : Nat → Slot}
    (hz : readLane d dict 0 = 0)
    (ht : ∀ i < n, check k (decodeRow w table i) = true) :
    Safe k (RowAt (decodeDictRow w d table dict) n) := by
  rintro _ ⟨i,hi,rfl⟩ y hy hn
  have he := ht i hi
  simp only [check,Bool.and_eq_true] at he
  simp only [launches,List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl
  · exact lane (y := 2) hz he.1.1.1.1 hn
  · exact lane (y := 4) hz he.1.1.1.2 hn
  · exact lane (y := 6) hz he.1.1.2 hn
  · exact lane (y := 8) hz he.1.2 hn
  · exact lane (y := 10) hz he.2 hn

def runBlock (k n : Nat) (rows : Nat → Row) (lo len : Nat) :=
  (List.range len).all fun j => if lo+j < n then check k (rows (lo+j)) else true

theorem span {k n lo len : Nat} {rows : Nat → Row}
    (h : runBlock k n rows lo len = true) :
    BlockSpan (fun i => i < n → check k (rows i) = true) lo (lo+len) := by
  intro i hl hu hi
  simp only [runBlock,List.all_eq_true,List.mem_range] at h
  have ht := h (i-lo) (by omega)
  rw [show lo+(i-lo)=i by omega,ite_eq_left hi] at ht
  exact ht

end LangtonsAnt.Oblique.Fascia
