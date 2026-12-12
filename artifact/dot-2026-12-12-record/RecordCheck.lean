import WallSound

/-! A fresh-record test, conditional only on one bit in the untouched
column 9. No launch in the east roster can leave vertically at x=8
before first reaching x=9. All coordinates here are relative to the cut. -/
namespace LangtonsAnt.Oblique.Record
open WidthTen Wall

def test : Nat → Nat → Nat → Nat → Bool → Bool
  | k,b,x,h,e =>
    if x == 0 || 8 < x || Mirror.outside h then true
    else match k with
    | 0 => true
    | k+1 =>
      let a := 11*(x-1)
      let i := a+h-1
      let u := upBit false (b.testBit i) e
      let m := Mirror.shift h u
      if Mirror.outside m then x != 8
      else
        let j := a+m-1
        let r := outBit false (b.testBit j) u
        test k (b ^^^ (1 <<< i) ^^^ (1 <<< j)) (Mirror.shift x r) (Mirror.shift m r) r

def checkLane (k b id y : Nat) : Bool :=
  id == 0 || test k b 1 (y+1) true

def check (k : Nat) (r : Row) : Bool :=
  r.z.testBit 97 ||
    (checkLane k r.z r.l.e2 2 && checkLane k r.z r.l.e4 4 &&
     checkLane k r.z r.l.e6 6 && checkLane k r.z r.l.e8 8 &&
     checkLane k r.z r.l.e10 10)

def Safe (k : Nat) (D : Row → Prop) : Prop :=
  ∀ r, D r → ∀ y ∈ launches, r.l.east y ≠ 0 → r.z.testBit 97 = false →
    test k r.z 1 (y.toNat+1) true = true

theorem lane_sound {k b id d : Nat} {dict : Nat → Slot} {y : Int}
    (hz : readLane d dict 0 = 0) (ht : checkLane k b id y.toNat = true)
    (hn : readLane d dict id ≠ 0) : test k b 1 (y.toNat+1) true = true := by
  simp only [checkLane, Bool.or_eq_true, beq_iff_eq] at ht
  exact ht.resolve_left (fun he => hn (he.symm ▸ hz))

theorem sound {k n w d : Nat} {table : Nat → PackedBlock} {dict : Nat → Slot}
    (hz : readLane d dict 0 = 0)
    (ht : ∀ i < n, check k (decodeRow w table i) = true) :
    Safe k (RowAt (decodeDictRow w d table dict) n) := by
  rintro _ ⟨i,hi,rfl⟩ y hy hn hb
  have he := ht i hi
  change (decodeRow w table i).z.testBit 97 = false at hb
  simp only [check,hb,Bool.false_or,Bool.and_eq_true] at he
  simp only [launches,List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl
  · exact lane_sound (y := 2) hz he.1.1.1.1 hn
  · exact lane_sound (y := 4) hz he.1.1.1.2 hn
  · exact lane_sound (y := 6) hz he.1.1.2 hn
  · exact lane_sound (y := 8) hz he.1.2 hn
  · exact lane_sound (y := 10) hz he.2 hn

def runBlock (k n : Nat) (rows : Nat → Row) (lo len : Nat) : Bool :=
  (List.range len).all fun j => if lo+j < n then check k (rows (lo+j)) else true

theorem span {k n lo len : Nat} {rows : Nat → Row}
    (h : runBlock k n rows lo len = true) :
    BlockSpan (fun i => i < n → check k (rows i) = true) lo (lo+len) := by
  intro i hl hu hi
  simp only [runBlock,List.all_eq_true,List.mem_range] at h
  have ht := h (i-lo) (by omega)
  rw [show lo+(i-lo)=i by omega,ite_eq_left hi] at ht
  exact ht

#print axioms sound
end LangtonsAnt.Oblique.Record
