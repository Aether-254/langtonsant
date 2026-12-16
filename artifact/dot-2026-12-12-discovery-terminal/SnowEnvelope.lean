import SnowTerminal

/-!
# The all-fresh envelope supplied by the extended spirals

These are sufficient conditions on (B,n), not necessary conditions
for arbitrary walks. When shortening the observation interval the
initial board is unchanged; some marks may no longer be queried.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Spiral
open Ink Survey

variable {B r n p q a C : Nat}

theorem full_prefix (h : (n-(2*B+3))*(n-(2*B+3))≤4*B+1) :
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧
      (∀ i, i<n → First f.toState i) ∧ reach f.toState n=n := by
  obtain ⟨f,hd,hb,_,ha,hv,_⟩ := exact_marks h
  let N := 2*B+3+(n-(2*B+3))
  have hn : n≤N := by unfold N;omega
  have hl := (gap f.toState 0 n).2
  simp only [Nat.zero_add,show reach f.toState 0=0 from rfl] at hl
  have hu := (gap f.toState n (N-n)).2
  rw [Nat.add_sub_of_le hn] at hu
  change reach f.toState N=N at hv
  exact ⟨f,hd,hb,fun i hi => ha i (Nat.lt_of_lt_of_le hi hn),by omega⟩

/-- Each of the new points is an obstruction to a universal price. -/
theorem obstruction (hp : Price p q a C) (h : r*r≤4*B+1) :
    q*(2*B+3+r)≤p*(2*B+3+r)+a*B+C := by
  obtain ⟨f,hd,hb,_,_,hv,_⟩ := exact_marks h
  have := hp f hd (2*B+3+r)
  rwa [hb,hv] at this

/-- Difference between the integer opening-square ceiling and 2B+3.
    At B=0 the separate four-query ceiling gives 1, not 2. -/
def offset (B : Nat) := if B=0 then 1 else B/2+2

def covered (B : Nat) := B≤7 ∨ B=9

theorem coverage : offset B*offset B≤4*B+1 ↔ covered B := by
  by_cases hz : B=0
  · subst B
    simp [offset,covered]
  unfold offset covered
  rw [ite_eq_right hz]
  let i := B/2
  change (i+2)*(i+2)≤4*B+1 ↔ _
  have hb : 2*i≤B ∧ B≤2*i+1 := by unfold i;omega
  have he : (i+2)*(i+2)=i*i+4*i+4 := by rw [Nat.add_mul,Nat.mul_add];omega
  rw [he]
  constructor
  · intro h
    by_cases hi : 5≤i
    · have := Nat.mul_le_mul_right i hi
      omega
    by_cases hj : i=4
    · rw [hj] at h
      omega
    omega
  · intro h
    have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases hi with hh|hh|hh|hh|hh <;> rw [hh] <;> omega

#print axioms full_prefix
#print axioms obstruction
#print axioms coverage
end LangtonsAnt.Oblique.Clock.Snow.Spiral
