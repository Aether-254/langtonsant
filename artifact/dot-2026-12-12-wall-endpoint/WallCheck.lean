import MirrorCheck

/-!
# Check only the location of a possible wall hit

An auxiliary finite replay need not bound the peak position, and need
not even test seeds. At a west return, a timeout, or at budget zero in
the strip, the only remaining obligation is discharged by the original
roster. If an actual wall occurs before then it must be near the cut.
-/
namespace LangtonsAnt.Oblique.Wall
open WidthTen

def upBit (o c e : Bool) := if o then c != e else c == e
def outBit (o c u : Bool) := if o then c == u else c != u

def test (o : Bool) (cap : Nat) : Nat → Nat → Nat → Nat → Bool → Bool
  | k,b,x,h,e =>
    if Mirror.outside h then decide (x ≤ cap)
    else if x == 0 then true
    else match k with
    | 0 => true
    | k+1 =>
      let a := 11*(x-1)
      let i := a+h-1
      let u := upBit o (b.testBit i) e
      let m := Mirror.shift h u
      if Mirror.outside m then decide (x ≤ cap)
      else
        let j := a+m-1
        let r := outBit o (b.testBit j) u
        test o cap k (b ^^^ (1 <<< i) ^^^ (1 <<< j)) (Mirror.shift x r) (Mirror.shift m r) r

def start (o : Bool) (y : Nat) := if o then y else y+1

def checkLane (o : Bool) (cap k b id y : Nat) : Bool :=
  id == 0 || test o cap k b 1 (start o y) true

def check (o : Bool) (cap k : Nat) (r : Row) : Bool :=
  checkLane o cap k r.z r.l.e2 2 && checkLane o cap k r.z r.l.e4 4 &&
  checkLane o cap k r.z r.l.e6 6 && checkLane o cap k r.z r.l.e8 8 &&
  checkLane o cap k r.z r.l.e10 10

def Safe (o : Bool) (cap k : Nat) (D : Row → Prop) : Prop :=
  ∀ r, D r → ∀ y ∈ launches, r.l.east y ≠ 0 → test o cap k r.z 1 (start o y.toNat) true = true

theorem lane_sound {o : Bool} {cap k b id d : Nat} {dict : Nat → Slot} {y : Int}
    (hz : readLane d dict 0 = 0) (ht : checkLane o cap k b id y.toNat = true)
    (hn : readLane d dict id ≠ 0) : test o cap k b 1 (start o y.toNat) true = true := by
  simp only [checkLane, Bool.or_eq_true, beq_iff_eq] at ht
  exact ht.resolve_left (fun he => hn (he.symm ▸ hz))

theorem sound {o : Bool} {cap k n w d : Nat} {table : Nat → PackedBlock} {dict : Nat → Slot}
    (hz : readLane d dict 0 = 0)
    (ht : ∀ i < n, check o cap k (decodeRow w table i) = true) :
    Safe o cap k (RowAt (decodeDictRow w d table dict) n) := by
  rintro _ ⟨i,hi,rfl⟩ y hy hn
  have he := ht i hi
  simp only [check,Bool.and_eq_true] at he
  simp only [launches,List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl
  · exact lane_sound (y := 2) hz he.1.1.1.1 hn
  · exact lane_sound (y := 4) hz he.1.1.1.2 hn
  · exact lane_sound (y := 6) hz he.1.1.2 hn
  · exact lane_sound (y := 8) hz he.1.2 hn
  · exact lane_sound (y := 10) hz he.2 hn

def runBlock (o : Bool) (cap k n : Nat) (rows : Nat → Row) (lo len : Nat) : Bool :=
  (List.range len).all fun j => if lo+j < n then check o cap k (rows (lo+j)) else true

theorem span {o : Bool} {cap k n lo len : Nat} {rows : Nat → Row}
    (h : runBlock o cap k n rows lo len = true) :
    BlockSpan (fun i => i < n → check o cap k (rows i) = true) lo (lo+len) := by
  intro i hl hu hi
  simp only [runBlock,List.all_eq_true,List.mem_range] at h
  have ht := h (i-lo) (by omega)
  rw [show lo+(i-lo)=i by omega,ite_eq_left hi] at ht
  exact ht

#print axioms sound
#print axioms span
end LangtonsAnt.Oblique.Wall
