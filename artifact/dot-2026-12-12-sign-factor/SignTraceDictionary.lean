import SignTraceLink

/-!
# Exact factor dictionaries

A family selects any collection of physical (initial state,
window start) pairs. It may be infinite. Membership in its
factor dictionary is mathematical, not a decision procedure
for an infinite trajectory.
-/

namespace LangtonsAnt.SignTrace

abbrev Family := State → Nat → Prop

def orbit (s : State) : Family := fun t _ => t=s

def Axis (F : Family) (A : Int) :=
  ∀ s a, F s a → axisParity (run s a)=A

def blocks : Nat → List Block
  | 0 => [[]]
  | n+1 => (blocks n).map (false :: ·) ++ (blocks n).map (true :: ·)

def Occurs (F : Family) (R : Board) (n : Nat) (w : Block) :=
  ∃ s a, F s a ∧ word R s a n=w

noncomputable def dictionary (F : Family) (R : Board) (n : Nat) : List Block := by
  classical
  exact (blocks n).filter (fun w => decide (Occurs F R n w))

noncomputable def complexity (F : Family) (R : Board) (n : Nat) :=
  (dictionary F R n).length

variable {D : List Block} {w : Block} {F : Family} {s : State} {R : Board} {a n : Nat}

theorem orbit_axis (s : State) : Axis (orbit s) (axisParity s) := by
  rintro t a rfl
  exact axisParity_run _ _

theorem generated (h : w.length=n) : w∈blocks n := by
  induction n generalizing w with
  | zero =>
    have := List.eq_nil_of_length_eq_zero h
    simp [blocks,this]
  | succ n ih =>
    cases w with
    | nil => simp at h
    | cons b w =>
      have hw := ih (w:=w) (by simpa using h)
      rw [blocks,List.mem_append]
      cases b
      · exact Or.inl (List.mem_map_of_mem hw)
      exact Or.inr (List.mem_map_of_mem hw)

theorem prepend (b : Bool) (hd : D.Nodup) : (D.map (b :: ·)).Nodup := by
  apply List.pairwise_map.mpr
  exact hd.imp (fun h he => h (List.cons.inj he).2)

theorem unique (n : Nat) : (blocks n).Nodup := by
  induction n with
  | zero => simp [blocks]
  | succ n ih =>
    rw [blocks,List.nodup_append]
    refine ⟨prepend _ ih,prepend _ ih,?_⟩
    intro u hu v hv
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
    simp

theorem realized : w∈dictionary F R n ↔ Occurs F R n w := by
  classical
  simp only [dictionary,List.mem_filter,decide_eq_true_eq]
  refine and_iff_right_of_imp ?_
  rintro ⟨s,a,_,rfl⟩
  exact generated (length _ _ _ _)

theorem present (h : F s a) (R : Board) (n : Nat) :
    word R s a n∈dictionary F R n :=
  realized.mpr ⟨s,a,h,rfl⟩

theorem minimum (h : ∀ s a, F s a → word R s a n∈D) :
    complexity F R n≤D.length := by
  have hd : (dictionary F R n).Nodup := (unique n).filter _
  apply hd.length_le_of_subset
  intro w hw
  obtain ⟨s,a,ha,rfl⟩ := realized.mp hw
  exact h _ _ ha

end LangtonsAnt.SignTrace
