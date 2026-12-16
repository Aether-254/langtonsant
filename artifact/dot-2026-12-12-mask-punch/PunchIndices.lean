import NameTriangle

/-!
# Two disjoint in-range time slots for each of D fresh posts
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch

def pairs (p D : Nat) :=
  (List.range D).flatMap fun j => [tick p j,tick p j+1]

def holes (p a : Nat) := pairs p (gaps p a)

variable {p D a i n : Nat}

theorem in_pairs :
    i∈pairs p D ↔ ∃ j<D, i=tick p j ∨ i=tick p j+1 := by
  simp only [pairs,List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,or_false]

theorem pairs_next (p D : Nat) :
    pairs p (D+1)=pairs p D ++ [tick p D,tick p D+1] := by
  rw [pairs,List.range_succ,List.flatMap_append,List.flatMap_singleton];rfl

theorem pairs_length (p D : Nat) : (pairs p D).length=2*D := by
  induction D with
  | zero => rfl
  | succ D ih =>
    rw [pairs_next,List.length_append,ih]
    simp only [List.length_cons,List.length_nil]
    omega

theorem separated (hp : 0<p) (hi : i<D) : tick p i+1<tick p D := by
  have h := tick_mono p (show i+1≤D by omega)
  rw [tick_succ] at h
  omega

theorem pairs_distinct (hp : 0<p) (D : Nat) : (pairs p D).Nodup := by
  induction D with
  | zero => exact List.nodup_nil
  | succ D ih =>
    rw [pairs_next,List.nodup_append]
    refine ⟨ih,by simp,?_⟩
    intro i hi j hj
    obtain ⟨t,ht,he⟩ := in_pairs.mp hi
    have := separated hp ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    omega

theorem posts_fit (hi : i<gaps p a) :
    0<a ∧ a<p ∧ tick p i+1<window p a := by
  have ha : 0<a := by
    by_cases hz : a=0
    · simp [gaps,hz] at hi
    omega
  have hr : 0<retreat p a := by
    by_cases hz : retreat p a=0
    · have he := (gaps_iff (p:=p) (n:=0) ha).mpr (by rw [hz];omega)
      omega
    omega
  have hm : gaps p a*a≤retreat p a+a-1 := Nat.div_mul_le_self _ _
  have hh := tick_mono p (show i+1≤gaps p a by omega)
  rw [tick_succ] at hh
  unfold window
  unfold retreat at hr hm
  omega

theorem holes_spec (p a : Nat) :
    (holes p a).Nodup ∧ (holes p a).length=2*gaps p a ∧
      ∀ i∈holes p a, i<window p a := by
  refine ⟨?_,pairs_length _ _,?_⟩
  · by_cases h : 0<gaps p a
    · have ha := posts_fit h
      exact pairs_distinct (by omega) _
    rw [holes,show gaps p a=0 by omega]
    exact List.nodup_nil
  intro i hi
  obtain ⟨j,hj,he⟩ := in_pairs.mp hi
  have := posts_fit hj
  omega

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.in_pairs
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.pairs_next
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.pairs_length
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.separated
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.pairs_distinct
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.posts_fit
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.holes_spec
