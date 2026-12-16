import SluiceRead

/-!
# A histogram-only test

The SILL boundary is clear exactly when A 0, A 3 and every
A i with i≥5 are absent before the repeated pivot.
-/
namespace LangtonsAnt.Pigment.Sluice
set_option maxHeartbeats 805000
variable {s : State} {n : Nat}

def Quiet (q : Int → Nat) :=
  q 1≤2 ∧ ((q 2≠3 ∧ q 3≤2) ∨ q 3=0) ∧ ∀ i≥6, q i=0

def Open (q : Int → Nat) := q 2=5 ∨ Quiet q

def Space (a : Int → Nat) := a 0=0 ∧ a 3=0 ∧ ∀ i≥5, a i=0

theorem Fresh.corner (e : Fresh s n) :
    histogram s n 1≤2 ↔ upperHits s n 0=0 := by
  have h := row_sum e (by decide : (1:Int)≠2)
  have w : upperHits s n 1=1 := e.fixed
  rw [show (1-1:Int)=0 by rfl,w] at h
  omega

theorem Fresh.third (e : Fresh s n) :
    ((histogram s n 2≠3 ∧ histogram s n 3≤2) ∨ histogram s n 3=0) ↔
      upperHits s n 3=0 := by
  have h := row_sum e (by decide : (3:Int)≠2)
  rw [show (3-1:Int)=2 by rfl] at h
  have x := e.three
  unfold upperHits histogram at h ⊢
  have y := e.upper 2
  omega

theorem Fresh.far (e : Fresh s n) :
    (∀ i≥6, histogram s n i=0) ↔ ∀ i≥5, upperHits s n i=0 := by
  constructor
  · intro h j b
    have q := (e.hole (by omega : j+1≠2)).mp (h (j+1) (by omega))
    simpa only [Int.add_sub_cancel,upperHits] using q.2
  intro h j b
  exact (e.hole (by omega : j≠2)).mpr ⟨h j (by omega),h (j-1) (by omega)⟩

theorem Fresh.test (e : Fresh s n) :
    Open (histogram s n) ↔ histogram s n 2=5 ∨ Space (upperHits s n) := by
  rw [Open,Quiet,Space,e.corner,e.third,e.far]

#print axioms Fresh.corner
#print axioms Fresh.third
#print axioms Fresh.far
#print axioms Fresh.test
end LangtonsAnt.Pigment.Sluice
