import FourteenTableClosure

/-!
# Independent row shards

The detail word for a row is used only there, never in a target lookup.
The checker may therefore receive separate streams for separate source
intervals, while checking every target against a common header table.
-/
namespace LangtonsAnt.Fourteen.Table
set_option maxHeartbeats 0

def Graph.withStream (G : Graph) (D : Nat → Nat) : Graph := {G with detail := D}

def Covered (G : Graph) (i j : Nat) : Prop :=
  ∀ k, i≤k → k<j → ∃ x, (G.withStream (fun _ => x)).check k=true

variable {G : Graph} {i j k q : Nat} {D : Nat → Nat}

theorem Covered.of_range (h : Range (G.withStream D).check i j) :
    Covered G i j := by
  intro m a b
  exact ⟨D m,h m a b⟩

theorem Covered.join (h : Covered G i j) (g : Covered G j k) :
    Covered G i k := by
  intro m a b
  by_cases e : m<j
  · exact h m a e
  · exact g m (by omega) b

theorem Prepared.control_of_covered (P : Prepared G) (all : Covered G 0 G.n)
    (init : G.initial q=true) : Control q := by
  let D := fun i => if h : i<G.n then Classical.choose (all i (Nat.zero_le _) h) else 0
  have R : Range (G.withStream D).check 0 (G.withStream D).n := by
    intro i _ h
    change i<G.n at h
    have E : D i = Classical.choose (all i (Nat.zero_le _) h) := dite_eq_left h
    have V := Classical.choose_spec (all i (Nat.zero_le _) h)
    rw [← E] at V
    exact V
  have P' : Prepared (G.withStream D) :=
    ⟨P.low,P.high,P.lowMarks,P.highMarks,P.patterns⟩
  exact P'.control R init

#print axioms Prepared.control_of_covered

end LangtonsAnt.Fourteen.Table
