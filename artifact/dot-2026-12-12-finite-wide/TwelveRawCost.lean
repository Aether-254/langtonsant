import TwelvePack
import TwelvePassage

/-!
# Compact clearance checker

A zero lane code always decodes to an empty lane. This one-way implication
allows a second, lighter replay pass without expanding the 8192-bit lanes.
The ordinary roster check still verifies the actual expanded vectors.
-/
namespace LangtonsAnt.Twelve

def rawLane (w : Nat) (table : Nat → PackedBlock) (i : Nat) (e : Int) : Nat :=
  let b := table (i/w)
  let j := i%w
  if e=2 then b.e2.get j else if e=4 then b.e4.get j else if e=6 then b.e6.get j
  else if e=8 then b.e8.get j else if e=10 then b.e10.get j else b.e12.get j

theorem rawLane_empty {w d i : Nat} {table : Nat → PackedBlock} {dict : Nat → Slot}
    {e : Int} (he : e ∈ ports) (h : rawLane w table i e = 0) :
    (decodeRow w d table dict i).l.east e = 0 := by
  simp only [ports,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [rawLane] at h <;> simp [decodeRow,Lanes.east,h,readLane]

def rawCostCheck (w k : Nat) (table : Nat → PackedBlock) (cost : Nat → Nat) (i : Nat) : Bool :=
  let cap := cost i
  let z := (table (i/w)).z.get (i%w)
  0 < cap && ports.all fun e =>
    let h := decodeTarget w table i e
    (h < 16 || cost (h/16) + h%16 ≤ cap) &&
    (h%16 == 15 || rawLane w table i e == 0 || clearBefore cap k z 1 (e.toNat+1) true)

theorem rated_of_raw {n k w d : Nat} {table : Nat → PackedBlock}
    {dict : Nat → Slot} {cost : Nat → Nat}
    (hv : Span (rowCheck gateVector (replay k) n (decodeRow w d table dict)
      (decodeTarget w table)) 0 n)
    (hc : Span (rawCostCheck w k table cost) 0 n) :
    Rated n k (decodeRow w d table dict) (decodeTarget w table) cost := by
  have hf (i : Nat) (hi : i < n) := Bool.and_eq_true_iff.mp (hc i (Nat.zero_le _) hi)
  have hg (i : Nat) (hi : i < n) (e : Int) (he : e ∈ ports) :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp (hf i hi).2 e he)
  refine ⟨hv,fun i hi => of_decide_eq_true (hf i hi).1,?_,?_⟩
  · intro i hi e he hn
    have h := (hg i hi e he).1
    simp only [Bool.or_eq_true,decide_eq_true_eq] at h
    omega
  · intro i hi e he hd hn
    have hh : rawLane w table i e ≠ 0 := fun h => hn (rawLane_empty he h)
    have h := (hg i hi e he).2
    simp only [Bool.or_eq_true,beq_iff_eq,hd,hh,false_or] at h
    exact h

#print axioms rated_of_raw

end LangtonsAnt.Twelve
