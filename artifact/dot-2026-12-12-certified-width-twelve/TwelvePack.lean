import TwelveRoster

/-!
# Dictionary decoder for span-twelve lanes

The checker refers only to decoded vectors.  No faithfulness, injectivity,
or even shape condition on the supplied dictionary is assumed.  A bad
compression can only change these vectors; it cannot certify unchecked
entries.  Row indices and projected targets are checked independently.
-/
namespace LangtonsAnt.Twelve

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
  e12 : Slot
  t2 : Slot
  t4 : Slot
  t6 : Slot
  t8 : Slot
  t10 : Slot
  t12 : Slot
  deriving Inhabited

/-- Dilate each k-bit group into the low half of a 2k-bit group. -/
def spreadStep (k x : Nat) : Nat :=
  (x ||| (x <<< k)) &&& ((2^4096-1) / (2^k+1))

/-- Place input bits 0…2047 at even positions 0…4094. -/
def spread (x : Nat) : Nat :=
  let t := spreadStep 1024 x
  let t := spreadStep 512 t
  let t := spreadStep 256 t
  let t := spreadStep 128 t
  let t := spreadStep 64 t
  let t := spreadStep 32 t
  let t := spreadStep 16 t
  let t := spreadStep 8 t
  let t := spreadStep 4 t
  let t := spreadStep 2 t
  let t := spreadStep 1 t
  t

/-- Even positions 2j for which the eleven-bit j has odd population. -/
def parityMask : Nat := 0x4114144114414114144141144114144114414114411414414114144114414114144141144114144141141441144141144114144114414114144141144114144114414114411414414114144114414114411414411441411414414114411414414114144114414114144141144114144114414114411414414114144114414114144141144114144141141441144141144114144114414114144141144114144141141441144141141441411441141441144141144114144141141441144141144114144114414114144141144114144114414114411414414114144114414114144141144114144141141441144141144114144114414114144141144114144114414114411414414114144114414114411414411441411414414114411414414114144114414114144141144114144114414114411414414114144114414114411414411441411414414114411414411441411441141441411414411441411414414114411414414114144114414114411414411441411414414114411414414114144114414114144141144114144114414114411414414114144114414114144141144114144141141441144141144114144114414114144141144114144114414114411414414114144114414114411414411441411414414114411414414114144114414114144141144114144114414114411414414114144114414114

/-- A lane code supplies the common bottom bit. The top bit completes
even population parity of the thirteen-bit column. No semantic lemma
is required here: only vectors after decoding enter the row checker. -/
def expand (low x : Nat) : Nat :=
  let t := spread x
  let odd := t &&& parityMask
  let high := if low=0 then odd else t ^^^ odd
  ((t ^^^ high) ||| (high <<< 4096)) <<< low

def readLane (d : Nat) (dict : Nat → Slot) (code : Nat) : Nat :=
  if code = 0 then 0 else
  let j := code/2
  expand (code%2) ((dict (j/d)).get (j%d))

def decodeRow (w d : Nat) (table : Nat → PackedBlock) (dict : Nat → Slot) (i : Nat) : Row :=
  let b := table (i/w)
  let j := i%w
  let rd := readLane d dict
  ⟨b.z.get j,⟨rd (b.w.get j),rd (b.e2.get j),rd (b.e4.get j),rd (b.e6.get j),
    rd (b.e8.get j),rd (b.e10.get j),rd (b.e12.get j)⟩⟩

def decodeTarget (w : Nat) (table : Nat → PackedBlock) (i : Nat) (e : Int) : Nat :=
  let b := table (i/w)
  let j := i%w
  if e=2 then b.t2.get j else if e=4 then b.t4.get j else if e=6 then b.t6.get j
  else if e=8 then b.t8.get j else if e=10 then b.t10.get j else b.t12.get j

example : expand 0 9 = 65 := by decide +kernel
example : expand 1 6 = 40 := by decide +kernel
example : expand 0 2 = 2^4098 := by decide +kernel
example : expand 1 (2^2047) = 2^4095 := by decide +kernel

end LangtonsAnt.Twelve

