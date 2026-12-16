import SluicePivot

/-!
# The lower histogram recovers the two layers

No chronology of visits is used. Counts at Q i determine all
pre-pivot A counts and the final color at every Q i.
-/
namespace LangtonsAnt.Pigment.Sluice
open Inlet
set_option maxHeartbeats 850000
variable {s u : State} {n m k : Nat} {i : Int}

def upperHits (s : State) (n : Nat) (i : Int) := count s (A i) (n+1)
def histogram (s : State) (n : Nat) (i : Int) := count s (Q i) (n+3)

theorem row_sum (e : Fresh s n) (h : i≠2) :
    upperHits s n i + upperHits s n (i-1) = (histogram s n i+1)/2 := by
  have a := e.off h
  have b := bit_bound s (Q i) (n+3)
  unfold upperHits histogram
  omega

theorem next_pair (e : Fresh s n) (f : Fresh u m) (z : histogram s n=histogram u m)
    (h : i≠2) :
    upperHits s n i=upperHits u m i ↔ upperHits s n (i-1)=upperHits u m (i-1) := by
  have a := row_sum e h
  have b := row_sum f h
  rw [z] at a
  omega

theorem upper_eq (e : Fresh s n) (f : Fresh u m) (z : histogram s n=histogram u m) :
    upperHits s n=upperHits u m := by
  have left (j : Nat) : upperHits s n (1-j)=upperHits u m (1-j) := by
    induction j with
    | zero =>
      rw [show 1-((0:Nat):Int)=1 by rfl]
      exact e.fixed.trans f.fixed.symm
    | succ j ih =>
      rw [show 1-((j+1:Nat):Int)=1-(j:Int)-1 by omega]
      exact (next_pair e f z (by omega)).mp ih
  have right (j : Nat) : upperHits s n (2+j)=upperHits u m (2+j) := by
    induction j with
    | zero =>
      rw [show 2+((0:Nat):Int)=2 by rfl]
      have x : upperHits s n 2=0 ↔ upperHits u m 2=0 := by
        have k := congrFun z 2
        unfold histogram at k
        unfold upperHits
        rw [←e.three,←f.three,k]
      have a := e.upper 2
      have b := f.upper 2
      unfold upperHits at x ⊢
      omega
    | succ j ih =>
      apply (next_pair e f z (by omega)).mpr
      rw [show 2+((j+1:Nat):Int)-1=2+(j:Int) by omega]
      exact ih
  funext i
  by_cases h : i≤1
  · have a := left (1-i).toNat
    rwa [show 1-((1-i).toNat:Int)=i by omega] at a
  have a := right (i-2).toNat
  rwa [show 2+((i-2).toNat:Int)=i by omega] at a

theorem central_bit (e : Fresh s n) :
    (run s (n+3)).board (Q 2)=true ↔ histogram s n 2≠2 := by
  have b : (run s (n+3)).board (Q 2)=true ↔ (run s n).dir=.north := e.branch
  rw [b,histogram]
  rcases e.cases_center with ⟨d,h⟩|⟨d,_,h⟩
  · exact iff_of_true d (by omega)
  exact iff_of_false (by rw [d];decide) (fun z => z h)

theorem bit_inj {j l : Nat} {p : Point} (h : bit s p j=bit u p l) :
    (run s j).board p=(run u l).board p := by
  unfold bit at h
  cases x : (run s j).board p <;> cases y : (run u l).board p <;>
    rw [x,y] at h <;> first | rfl | contradiction

theorem recover (e : Fresh s n) (f : Fresh u m) (z : histogram s n=histogram u m)
    (i : Int) :
    (run s (n+1)).board (A i)=(run u (m+1)).board (A i) ∧
    (run s (n+3)).board (Q i)=(run u (m+3)).board (Q i) := by
  have g := upper_eq e f z
  constructor
  · apply bit_inj
    rw [←Acount e.toArrival (Nat.le_refl _),←Acount f.toArrival (Nat.le_refl _)]
    exact congrFun g i
  by_cases h : i=2
  · subst i
    apply Bool.eq_iff_iff.mpr
    rw [central_bit e,central_bit f,z]
  have a := e.off h
  have b := f.off h
  have v := congrFun g i
  have w := congrFun g (i-1)
  have t := congrFun z i
  unfold histogram at t
  unfold upperHits at v w
  apply bit_inj
  omega

#print axioms row_sum
#print axioms next_pair
#print axioms upper_eq
#print axioms central_bit
#print axioms recover
end LangtonsAnt.Pigment.Sluice
