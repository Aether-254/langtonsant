import RidgeMachine

/-! The checker gives meaning to the packed data. No hypothesis
relates the packed array to an external search or enumeration. -/
namespace LangtonsAnt.Oblique.Ridge.Packed
open WidthTen (BlockSpan)

structure Data where
  size : Nat
  records : Nat → Nat
  lanes : Nat → Nat

def code (d : Data) (i : Nat) : Nat :=
  d.records (i / 32) >>> (336 * (i % 32))

def row (d : Data) (i : Nat) : Row :=
  let c := code d i
  ⟨c &&& 3, (c >>> 2) &&& (2^169-1), fun p =>
    d.lanes ((c >>> (251+11*(p/2))) &&& 2047)⟩

def dest (d : Data) (i p : Nat) : Nat :=
  ((code d i >>> (171+16*(p/2-1))) &&& 65535) % d.size

def test (d : Data) (i : Nat) := check (row d i) (fun p => row d (dest d i p))

def runBlock (d : Data) (lo len : Nat) : Bool :=
  (List.range len).all fun j => test d (lo+j)

def claim (d : Data) (i : Nat) := test d i = true

theorem span {d : Data} {lo len : Nat} (h : runBlock d lo len = true) :
    BlockSpan (claim d) lo (lo+len) := by
  intro i hl hu
  simp only [runBlock,List.all_eq_true,List.mem_range] at h
  have ht := h (i-lo) (by omega)
  rw [show lo+(i-lo)=i by omega] at ht
  exact ht

def rows (d : Data) (r : Row) := ∃ i, i < d.size ∧ r = row d i

theorem sound {d : Data} (hn : 0 < d.size)
    (hq : (row d 0).depth = 0) (hz : (row d 0).mask = 0)
    (hl : ((row d 0).lane 0).testBit 0 = true)
    (hr : BlockSpan (claim d) 0 d.size) : Closed (rows d) := by
  refine ⟨⟨row d 0,⟨0,hn,rfl⟩,hq,hz,hl⟩,?_⟩
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨fun p => row d (dest d i p),fun p => ⟨_,Nat.mod_lt _ hn,rfl⟩,hr _ (Nat.zero_le _) hi⟩

end LangtonsAnt.Oblique.Ridge.Packed
