import ReturnSource

/-!
# Testing only the first positive read-name collision per index
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

def candidate (s : State) (p a k : Nat) : Bool :=
  decide (0<k) && matching s p a k

def firstHit (s : State) (p a : Nat) :=
  (List.range (limit p a+1)).find? (candidate s p a)

def attempt (l : List Bool) (p a d r : Nat) : Option Nat :=
  let f := seed p a r
  match firstHit f.toState p a with
  | none => none
  | some k =>
    if physical f p a k && seen (boxed f) l d (tick p k) then some k else none

variable {s : State} {l : List Bool} {p a d r k j : Nat}

theorem candidate_iff : candidate s p a k=true ↔ 0<k ∧ Matches s p a k := by
  rw [candidate,Bool.and_eq_true,decide_eq_true_eq,matching_iff]

theorem hit_bounds (h : firstHit s p a=some k) :
    0<k ∧ k≤limit p a ∧ Matches s p a k := by
  obtain ⟨hk,hh⟩ := candidate_iff.mp (List.find?_some h)
  exact ⟨hk,Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_of_find?_eq_some h)),hh⟩

theorem first_le (h : firstHit s p a=some k) (hj : 0<j) (hm : Matches s p a j) :
    k≤j := by
  have hk := (hit_bounds h).2.1
  by_cases he : k≤j
  · exact he
  have hh : j∈List.range (limit p a+1) := List.mem_range.mpr (by omega)
  obtain ⟨_,u,v,hu,hv⟩ := List.find?_eq_some_iff_append.mp h
  have ht := List.pairwise_lt_range (n:=limit p a+1)
  rw [hu] at ht hh
  have hw := (List.pairwise_cons.mp (List.pairwise_append.mp ht).2.1).1
  rcases List.mem_append.mp hh with hl|hr
  · have hn := hv j hl
    rw [candidate_iff.mpr ⟨hj,hm⟩] at hn
    contradiction
  rcases List.mem_cons.mp hr with rfl|hr
  · exact Nat.le_refl _
  exact Nat.le_of_lt (hw j hr)

theorem attempt_iff :
    attempt l p a d r=some k ↔
      firstHit (seed p a r).toState p a=some k ∧ Pass (seed p a r).toState p a k ∧
      Visible (boxed (seed p a r)) l d (tick p k) := by
  unfold attempt
  dsimp only
  cases hx : firstHit (seed p a r).toState p a with
  | none => simp
  | some j =>
    simp only
    split
    · next he =>
      rw [Bool.and_eq_true,physical_iff,seen_iff] at he
      exact ⟨fun h => ⟨h,by rwa [←Option.some.inj h]⟩,And.left⟩
    next he =>
      rw [Bool.and_eq_true,physical_iff,seen_iff] at he
      constructor
      · intro h;contradiction
      rintro ⟨hh,h⟩
      exact (he (by rwa [Option.some.inj hh])).elim

theorem clean_success (h : Clean l p a d r) :
    ∃ k, attempt l p a d r=some k := by
  obtain ⟨⟨j,hj,hu,hm⟩,hs⟩ := h
  have hh : (firstHit (seed p a r).toState p a).isSome=true :=
    List.find?_isSome.mpr ⟨j,List.mem_range.mpr (by omega),candidate_iff.mpr ⟨hj,hm⟩⟩
  obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp hh
  obtain ⟨hp,_,hc⟩ := hit_bounds hk
  exact ⟨k,attempt_iff.mpr ⟨hk,hs k hp hc⟩⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.candidate_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.hit_bounds
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.first_le
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.attempt_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.clean_success
