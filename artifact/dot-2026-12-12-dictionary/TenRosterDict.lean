import TenRosterPack

/-! Quotient the six lane columns by shared bit-vector values. The dictionary
and packed rows need not be injective or faithful to a generator: the kernel
claims refer only to the exact values that the checker sees after lookup. -/
namespace LangtonsAnt.WidthTen

/-- Glue adjacent, independently proved intervals without re-evaluating any
individual chunk. The input proofs may use arbitrary subdivision sizes. -/
def BlockSpan (p : Nat → Prop) (lo hi : Nat) : Prop :=
  ∀ j, lo ≤ j → j < hi → p j

theorem BlockSpan.one {p : Nat → Prop} {j : Nat} (h : p j) : BlockSpan p j (j+1) := by
  intro i h₁ h₂
  rwa [show i = j by omega]

theorem BlockSpan.join {p : Nat → Prop} {l m h : Nat}
    (hl : BlockSpan p l m) (hr : BlockSpan p m h) : BlockSpan p l h := by
  intro i h₁ h₂
  by_cases hi : i < m
  · exact hl i h₁ hi
  · exact hr i (by omega) h₂

def readLane (d : Nat) (dict : Nat → Slot) (id : Nat) : Nat :=
  (dict (id/d)).get (id%d)

def decodeDictRow (w d : Nat) (table : Nat → PackedBlock) (dict : Nat → Slot) (i : Nat) : Row :=
  let r := decodeRow w table i
  let read := readLane d dict
  ⟨r.z,⟨read r.l.w, read r.l.e2, read r.l.e4, read r.l.e6, read r.l.e8, read r.l.e10⟩⟩

theorem roster_of_dictionary {w d n k : Nat}
    {table : Nat → PackedBlock} {dict : Nat → Slot} (hw : 0 < w) (hn : 0 < n)
    (hz : (decodeDictRow w d table dict 0).z = 0)
    (h0 : (decodeDictRow w d table dict 0).l.w.testBit 0 = true)
    (hc : ∀ j < (n+w-1)/w, chunkCheck w n k
      (decodeDictRow w d table dict) (decodeTarget w table) j = true) :
    Roster (RowAt (decodeDictRow w d table dict) n) :=
  roster_of_chunks hw hn hz h0 hc

theorem eventual_standard_of_dictionary {w d n k : Nat}
    {table : Nat → PackedBlock} {dict : Nat → Slot}
    (hw : 0 < w) (hn : 0 < n)
    (hz : (decodeDictRow w d table dict 0).z = 0)
    (h0 : (decodeDictRow w d table dict 0).l.w.testBit 0 = true)
    (hc : ∀ j < (n+w-1)/w, chunkCheck w n k
      (decodeDictRow w d table dict) (decodeTarget w table) j = true)
    {s : State} (hf : FiniteSupport s.board) (B : Int) (N : Nat)
    (hs : ∀ j, N ≤ j → B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B+10) :
    ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v :=
  eventual_standard_of_roster (roster_of_dictionary hw hn hz h0 hc) hf B N hs

#print axioms roster_of_dictionary
#print axioms eventual_standard_of_dictionary
end LangtonsAnt.WidthTen
