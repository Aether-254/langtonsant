import EntryVisible

/-!
# Twenty-four certified reads per aligned block

This is a partial converse only: a 104-periodic record sequence with
the standard offsets forces particular reads, without deciding the
other eighty by this test.
-/
namespace LangtonsAnt.FinitePassage.Span

namespace Entry

def fixed (i : Nat) : Bool :=
  decide ((3≤i ∧ i≤8) ∨ (38≤i ∧ i≤51) ∨ (95≤i ∧ i≤96) ∨ (101≤i ∧ i≤102))

theorem count : ((List.range 104).filter fixed).length=24 := by decide +kernel

def hits (start : Nat) (indices : List Nat) (l : List Bool) : Bool :=
  indices.all (fun j => l[j]? == some (Stencil.word.testBit ((start+j)%104)))

theorem hits_read {s : State} {n start T i : Nat} {indices : List Nat}
    (h : hits start indices (reads (run s T) n)=true) (hi : i∈indices) (hn : i<n) :
    readColor s (T+i)=standardColor (start+i) := by
  have hh := beq_iff_eq.mp (List.all_eq_true.mp h i hi)
  rw [reads,List.getElem?_map,List.getElem?_range hn] at hh
  rw [standardColor_eq_certifiedColor,Stencil.bits]
  unfold readColor
  rw [run_add]
  exact Option.some.inj hh

def shared : List Nat := [0,1,6,7,12,13,14,15,16,17]

theorem hits_ten : hits 38 (List.range 14) (uniqueTen++suffix)=true := by decide +kernel

theorem hits_fourteen : (choices.map (· ++ suffix)).all (hits 95 shared)=true := by decide +kernel

end Entry
open Entry
variable {s : State} {a b c d : Int} {U : Nat}

theorem PulseFrom.ten_match (h : PulseFrom s a b c d U) (hi : InkRectangle s a b c d)
    {k : Nat} (hk : 4≤k) {i : Nat} (hi' : i<14) :
    readColor s (U+104*k+38+i)=standardColor (38+i) := by
  apply hits_read (n:=14) (indices:=List.range 14) _ (List.mem_range.mpr hi') hi'
  rw [(h.patterns hi hk).1.ten.2]
  exact hits_ten

theorem PulseFrom.fourteen_match (h : PulseFrom s a b c d U) (hi : InkRectangle s a b c d)
    {k : Nat} (hk : 4≤k) {i : Nat} (hi' : i∈shared) :
    readColor s (U+104*k+95+i)=standardColor (95+i) := by
  have hh := List.all_eq_true.mp hits_fourteen _ (h.patterns hi hk).2.fourteen.2
  exact hits_read hh hi' (by simp [shared] at hi';omega)

theorem PulseFrom.twenty_four (h : PulseFrom s a b c d U) (hi : InkRectangle s a b c d)
    {k : Nat} (hk : 5≤k) {i : Nat} (hi' : fixed i=true) :
    readColor s (U+104*k+i)=standardColor i := by
  rw [fixed,decide_eq_true_eq] at hi'
  rcases hi' with ha|hb|hc
  · have hh := h.fourteen_match hi (k:=k-1) (by omega) (i:=i+9) (by simp [shared];omega)
    rw [show U+104*(k-1)+95+(i+9)=U+104*k+i by omega] at hh
    rw [hh,standardColor_eq_certifiedColor,standardColor_eq_certifiedColor,Stencil.bits,Stencil.bits]
    congr 1;omega
  · have hh := h.ten_match hi (k:=k) (by omega) (i:=i-38) (by omega)
    rwa [Nat.add_assoc,show 38+(i-38)=i by omega] at hh
  have hh := h.fourteen_match hi (k:=k) (by omega) (i:=i-95) (by simp [shared];omega)
  rwa [Nat.add_assoc,show 95+(i-95)=i by omega] at hh

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.Entry.count
#print axioms LangtonsAnt.FinitePassage.Span.PulseFrom.ten_match
#print axioms LangtonsAnt.FinitePassage.Span.PulseFrom.fourteen_match
#print axioms LangtonsAnt.FinitePassage.Span.PulseFrom.twenty_four
