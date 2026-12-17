import TraceHidden

/-!
# Three families, each indexed by an ordered phase
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel

inductive Mode where
  | full
  | even
  | odd
  deriving DecidableEq

def modes := [Mode.full,Mode.even,Mode.odd]

/-- The parity is taken in the reference stream f, *before* shifting. -/
def layer (f : Nat → Bool) : Mode → Nat → Bool
  | .full => f
  | .even => slice f 0
  | .odd => slice f 1

def view (f : Nat → Bool) (m : Mode) (j i : Nat) := layer f m (j+i)

def parity (r : Nat) : Mode := if r%2=0 then .even else .odd

def silent : Nat → Bool := fun _ => false

variable {s : State} {p z : Box} {w f : Nat → Bool} {T P : Nat}

theorem view_slice (f : Nat → Bool) (j r : Nat) :
    view f (parity r) j=slice (view f .full j) (j+r) := by
  funext i
  by_cases h : r%2=0
  · rw [parity,ite_eq_left h,Bool.eq_iff_iff]
    simp only [view,layer,slice,Bool.and_eq_true,decide_eq_true_eq]
    rw [show (j+i)%2=0%2 ↔ i%2=(j+r)%2 by omega]
  rw [parity,ite_eq_right h,Bool.eq_iff_iff]
  simp only [view,layer,slice,Bool.and_eq_true,decide_eq_true_eq]
  rw [show (j+i)%2=1%2 ↔ i%2=(j+r)%2 by omega]

theorem single (h : ¬Mixed w) {j : Nat} (hj : w j=true) (i : Nat) :
    Visible w i ↔ i%2=j%2 := by
  constructor
  · rintro ⟨k,hk,he⟩
    exact Classical.byContradiction (fun hn => h (mixed_of_pair hk hj (by omega)))
  intro e;exact ⟨j,hj,e.symm⟩

theorem named {j : Nat} (h : Projection s p T w)
    (hg : Suffix s p T (view f .full j)) (ho : Nonempty w) :
    ∃ m, w=view f m j := by
  by_cases hm : Mixed w
  · exact ⟨.full,funext (fun i => ((h.full hm) i).symm.trans (hg i))⟩
  obtain ⟨k,hk⟩ := ho
  refine ⟨parity (j+k),?_⟩
  rw [view_slice]
  funext i
  rw [Bool.eq_iff_iff,h i,hg i,single hm hk]
  simp only [slice,Bool.and_eq_true,decide_eq_true_eq]
  rw [show (j+(j+k))%2=k%2 by omega]

theorem view_cycle (hc : Cycle f P) (he : P%2=0) (m : Mode) (j : Nat) :
    Cycle (view f m j) P := by
  have h : Cycle (layer f m) P := by
    cases m
    · exact hc
    · exact hc.slice_period he _
    · exact hc.slice_period he _
  intro i
  rw [view,←Nat.add_assoc,h,view]

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.view_slice
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.single
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.named
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.view_cycle
