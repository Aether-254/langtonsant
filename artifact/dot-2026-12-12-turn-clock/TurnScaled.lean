import TurnRule

/-!
# Allowing a common denominator

A scaled clock for G modulo m means an integer clock for k*G
modulo k*m with some positive integer k. This is exactly the
extension obtained by allowing a common denominator and clearing
it first. The cell test then disappears, and k=4 always suffices.
-/
namespace LangtonsAnt.ReadClock

def scaled (k : Int) (G : TurnToll) : TurnToll := fun q d b => k * G q d b

def Scalable (m a : Int) (G : TurnToll) : Prop :=
  ∃ k : Int, 0 < k ∧ ∃ W P, TurnLaw (k*m) a (scaled k G) W P

theorem contrast_scaled (a k : Int) (G : TurnToll) (q : Point) :
    contrast a (scaled k G) q = k * contrast a G q := by
  simp only [contrast,scaled,Int.mul_add,Int.mul_sub]

private theorem rewrite_four (k x : Int) : 4*(k*x) = k*(4*x) := Int.mul_left_comm _ _ _

theorem signature_scaled (a k : Int) (G : TurnToll) (x y : Int) :
    signature a (scaled k G) x y = k * signature a G x y := by
  unfold signature
  split <;>
    simp only [contrastSum,contrast,scaled,Int.mul_add,Int.mul_sub,rewrite_four k]

theorem scaled_spin {m a : Int} {G : TurnToll} (h : SpinRule m a G) (k : Int) :
    SpinRule (k*m) a (scaled k G) := by
  intro x y
  obtain ⟨d,hd⟩ := h x y
  exact ⟨d,by rw [signature_scaled,hd,Int.mul_assoc]⟩

theorem clear_four (m a : Int) (G : TurnToll) : Solvable (4*m) a (scaled 4 G) := by
  intro q
  exact ⟨contrast a G q,by rw [contrast_scaled];simp⟩

theorem denominator_four {m a : Int} {G : TurnToll} (h : SpinRule m a G) :
    ∃ W P, TurnLaw (4*m) a (scaled 4 G) W P :=
  (turn_classification _ _ _).mpr ⟨clear_four m a G,scaled_spin h 4⟩

theorem scaled_classification (m a : Int) (G : TurnToll) :
    Scalable m a G ↔ SpinRule m a G := by
  constructor
  · rintro ⟨k,hk,W,P,h⟩ x y
    obtain ⟨d,hd⟩ := (turn_necessary h).2 x y
    rw [signature_scaled,Int.mul_assoc] at hd
    exact ⟨d,Int.eq_of_mul_eq_mul_left (by omega) hd⟩
  · intro h
    exact ⟨4,by decide,denominator_four h⟩

end LangtonsAnt.ReadClock
