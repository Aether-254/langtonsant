import GuideLimit
import EntranceChecker

/-!
# A phase label independent of the choice of standard certificate

Use the time at which the prescribed standardColor word begins
(phase zero), not the earliest time with an arbitrary cyclic shift.
All such times are congruent modulo 104. Their residue modulo 8 is
therefore fixed too.
-/
namespace LangtonsAnt.Pigment.Beacon
open Ledger Guide
set_option maxHeartbeats 0
variable {s z : State} {n k i j : Nat} {v w : Point}

def Aligned (s : State) (n : Nat) := ∃ v, StandardHighwayFrom s n v
def Phase (s : State) (i : Nat) := ∃ n, Aligned s n ∧ n%104=i
def tag (i : Nat) : Bool := decide (i%8=0)
def Bit (s : State) (b : Bool) := ∃ i, Phase s i ∧ tag i=b

theorem ordered (a : Aligned s n) (b : Aligned s k) (l : n≤k) : n%104=k%104 := by
  obtain ⟨v,x⟩ := a
  obtain ⟨w,y⟩ := b
  obtain ⟨d,e⟩ := Nat.le.dest l
  have eq (r : Nat) : standardColor (d+r)=standardColor r := by
    rw [←x.2,←Nat.add_assoc,e,y.2]
  have h : d%104=0 := by
    apply Classical.byContradiction
    intro bad
    apply blank_minimal_read_period (d%104) (by omega) (by omega)
    intro r
    rw [Nat.add_assoc,blank_standard.2,blank_standard.2,←eq r]
    unfold standardColor
    rw [show (r+d%104)%104=(d+r)%104 by omega]
  omega

theorem congruent (a : Aligned s n) (b : Aligned s k) : n%104=k%104 := by
  rcases Nat.le_total n k with l|l
  · exact ordered a b l
  exact (ordered b a l).symm

theorem unique (a : Phase s i) (b : Phase s j) : i=j := by
  obtain ⟨n,h,rfl⟩ := a
  obtain ⟨k,g,rfl⟩ := b
  exact congruent h g

theorem bit_unique {p q : Bool} (a : Bit s p) (b : Bit s q) : p=q := by
  obtain ⟨_,x,rfl⟩ := a
  obtain ⟨_,y,rfl⟩ := b
  exact congrArg tag (unique x y)

theorem bit_iff (a : Aligned s n) : Bit s true ↔ n%8=0 := by
  have b : Bit s (tag (n%104)) := ⟨_,⟨_,a,rfl⟩,rfl⟩
  constructor
  · intro h
    have x := bit_unique b h
    rw [tag,decide_eq_true_eq] at x
    omega
  intro u
  rwa [show tag (n%104)=true by rw [tag,decide_eq_true_eq];omega] at b

theorem transport (h : EqualReads s z) (a : Aligned s n) : Aligned z n := by
  obtain ⟨_,p⟩ := a
  refine ⟨_,standard_of_trace ?_⟩
  exact fun k => (h _).symm.trans (p.2 k)

theorem shift (h : EqualReads s z) (a : Phase s i) : Phase z i := by
  obtain ⟨n,p,rfl⟩ := a
  exact ⟨_,transport h p,rfl⟩

theorem exists_phase (h : EventuallyStandard s) : ∃ i, Phase s i := by
  obtain ⟨n,v,_,p⟩ := h
  exact ⟨n%104,n,⟨v,p⟩,rfl⟩

#print axioms congruent
#print axioms unique
#print axioms bit_iff
#print axioms shift
end LangtonsAnt.Pigment.Beacon
