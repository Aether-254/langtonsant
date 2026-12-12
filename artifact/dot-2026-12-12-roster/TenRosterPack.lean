import TenRosterChunks

namespace LangtonsAnt.WidthTen

/-- Fixed-width digits packed in a little-endian natural. Each field in
each block can choose its own width. Data are untrusted; the closure
checker still verifies every represented row and every transfer. -/
structure Slot where
  width : Nat
  bits : Nat
  deriving Inhabited

def Slot.get (s : Slot) (i : Nat) : Nat :=
  (s.bits >>> (s.width*i)) % 2^s.width

structure PackedBlock where
  z : Slot
  w : Slot
  e2 : Slot
  e4 : Slot
  e6 : Slot
  e8 : Slot
  e10 : Slot
  t2 : Slot
  t4 : Slot
  t6 : Slot
  t8 : Slot
  t10 : Slot
  deriving Inhabited

def PackedBlock.row (b : PackedBlock) (i : Nat) : Row :=
  ⟨b.z.get i,⟨b.w.get i,b.e2.get i,b.e4.get i,b.e6.get i,b.e8.get i,b.e10.get i⟩⟩

def PackedBlock.target (b : PackedBlock) (i : Nat) (y : Int) : Nat :=
  if y=2 then b.t2.get i else if y=4 then b.t4.get i else if y=6 then b.t6.get i
  else if y=8 then b.t8.get i else if y=10 then b.t10.get i else 0

def decodeRow (w : Nat) (lookup : Nat → PackedBlock) (i : Nat) : Row :=
  (lookup (i/w)).row (i%w)

def decodeTarget (w : Nat) (lookup : Nat → PackedBlock) (i : Nat) (y : Int) : Nat :=
  (lookup (i/w)).target (i%w) y

/-- Any successful packed representation meets the same semantic result.
No proposition about the generator's output is trusted. -/
theorem eventual_standard_of_packed_blocks {w n k : Nat} {lookup : Nat → PackedBlock}
    (hw : 0 < w) (hn : 0 < n)
    (hz : (decodeRow w lookup 0).z = 0)
    (h0 : (decodeRow w lookup 0).l.w.testBit 0 = true)
    (hc : ∀ j < (n+w-1)/w, chunkCheck w n k
      (decodeRow w lookup) (decodeTarget w lookup) j = true)
    {s : State} (hf : FiniteSupport s.board) (B : Int) (N : Nat)
    (hs : ∀ j, N ≤ j → B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B+10) :
    ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v :=
  eventual_standard_of_chunks hw hn hz h0 hc hf B N hs

#print axioms eventual_standard_of_packed_blocks

end LangtonsAnt.WidthTen
