import PlaneBoth

/-!
# Sharp supporting-line obstruction through the initial head

The normal is existential and chosen with knowledge of the path.
The bound does not apply to a translated boundary displaced from
the head, or to paths that later cross back into the old region.
-/
namespace LangtonsAnt.Pigment.Plane
set_option maxHeartbeats 750000
variable {s : State} {ps : List Point}

def Side (s : State) (m : Nat) :=
  ∃ d : Point, d≠(0,0) ∧ ∀ j<m, 0≤dot d (displacement s j)

def Half (s : State) :=
  ∃ d : Point, d≠(0,0) ∧ ∀ j, 0≤dot d (displacement s j)

def Never (goal : Point → Bool) (s : State) :=
  ∀ j, goal (v s j)=false

theorem east_v (e : s.dir=.east) (j : Nat) : v s j=displacement s j := by
  rw [v,e]
  rfl

theorem horizon (m : Nat) :
    (∃ f : FiniteState, f.black.length≤2 ∧ Side f.toState m) ↔ m≤253 := by
  constructor
  · rintro ⟨f,l,d,z,a⟩
    by_cases b : m≤253
    · exact b
    have t := obstruction d z (fun i e => a i (by omega)) (full f _)
    omega
  intro b
  obtain ⟨f,e,_,l,w,_⟩ := latest.2
  refine ⟨f,Nat.le_of_eq l,(-1,-1),by decide,fun j h => ?_⟩
  have a := w j (by omega)
  rw [east_v (s:=f.toState) e,reverseSum,decide_eq_false_iff_not] at a
  simp only [dot,Int.neg_one_mul]
  omega

theorem protected_min (a : Half s) (h : Covers s 253 ps) : 3≤ps.length := by
  obtain ⟨d,z,b⟩ := a
  exact obstruction d z (fun i _ => b i) h

theorem plus_never : Never plus Kite.starter.toState := by
  intro j
  have a := plus_path j
  rw [east_v (s:=Kite.starter.toState) rfl,plus,decide_eq_false_iff_not]
  change ¬ (run Kite.starter.toState j).pos.1 - 0 + ((run Kite.starter.toState j).pos.2 - 0) < 0
  unfold weight at a
  omega

theorem minus_never : Never minus other.toState := by
  intro j
  have a := minus_path j
  rw [east_v (s:=other.toState) rfl,minus,decide_eq_false_iff_not]
  change ¬ (run other.toState j).pos.1 - 0 - ((run other.toState j).pos.2 - 0) < 0
  omega

theorem plus_half : Half Kite.starter.toState := by
  refine ⟨(1,1),by decide,fun i => ?_⟩
  have a := plus_never i
  rw [east_v (s:=Kite.starter.toState) rfl,plus,decide_eq_false_iff_not] at a
  simp only [dot,Int.one_mul]
  omega

theorem minimum (c : Nat) :
    ((∃ f : FiniteState, f.black.length≤c ∧ Half f.toState) ↔ 3≤c) ∧
    ((∃ f : FiniteState, f.black.length≤c ∧ Half f.toState ∧
      EventuallyStandard f.toState) ↔ 3≤c) := by
  have lo (f : FiniteState) (b : f.black.length≤c) (h : Half f.toState) :=
    Nat.le_trans (protected_min h (full f 253)) b
  exact ⟨⟨fun ⟨f,b,h⟩ => lo f b h,fun h => ⟨Kite.starter,h,plus_half⟩⟩,
    ⟨fun ⟨f,b,h,_⟩ => lo f b h,fun h => ⟨Kite.starter,h,plus_half,plus_road⟩⟩⟩

theorem diagonal (c : Nat) (goal : Point → Bool) (a : goal=plus ∨ goal=minus) :
    ((∃ f : FiniteState, f.black.length≤c ∧ Never goal f.toState) ↔ 3≤c) ∧
    ((∃ f : FiniteState, f.black.length≤c ∧ Never goal f.toState ∧
      EventuallyStandard f.toState) ↔ 3≤c) := by
  have lo (f : FiniteState) (b : f.black.length≤c) (h : Never goal f.toState) : 3≤c := by
    by_cases z : 3≤c
    · exact z
    have l : f.black.length≤2 := by omega
    rcases a with rfl|rfl
    · obtain ⟨k,_,o⟩ := plus_bounds.2.2.1 _ _ (full f _) l
      rw [h k] at o;contradiction
    obtain ⟨k,_,o⟩ := minus_bounds.2.2.1 _ _ (full f _) l
    rw [h k] at o;contradiction
  have hi (z : 3≤c) : ∃ f : FiniteState, f.black.length≤c ∧ Never goal f.toState ∧
      EventuallyStandard f.toState := by
    rcases a with rfl|rfl
    · exact ⟨Kite.starter,z,plus_never,plus_road⟩
    exact ⟨other,z,minus_never,minus_road⟩
  refine ⟨⟨fun ⟨f,b,h⟩ => lo f b h,?_⟩,⟨fun ⟨f,b,h,_⟩ => lo f b h,hi⟩⟩
  intro z
  obtain ⟨f,b,h,_⟩ := hi z
  exact ⟨f,b,h⟩

#print axioms horizon
#print axioms protected_min
#print axioms plus_never
#print axioms minus_never
#print axioms plus_half
#print axioms minimum
#print axioms diagonal
end LangtonsAnt.Pigment.Plane
