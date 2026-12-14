import PassageMoment

/-!
# Paying for the first three entries

Among fresh reached cuts at most one has depth one, and the depth-two
cuts obey a quadratic budget. Counting every other cut three times
already yields a strong finite bound, well before large shelves fit.
-/
namespace LangtonsAnt.FinitePassage
open Catalogue

private def countAt (s : State) (i d : Nat) (xs : List Int) :=
  xs.filter (fun X => decide ((stack X s i).length=d))

private theorem counted {s : State} {i d : Nat} {xs : List Int} {X : Int}
    (h : X∈countAt s i d xs) : X∈xs ∧ (stack X s i).length=d :=
  ⟨(List.mem_filter.mp h).1,of_decide_eq_true (List.mem_filter.mp h).2⟩

private theorem first_three {s : State} {i : Nat} {xs : List Int}
    (h : ∀ X∈xs, stack X s i ≠ []) :
    2*xs.length ≤ total s i xs + (countAt s i 1 xs).length ∧
    3*xs.length ≤ total s i xs + 2*(countAt s i 1 xs).length + (countAt s i 2 xs).length := by
  induction xs with
  | nil => simp [countAt]
  | cons X xs ih =>
    obtain ⟨h1,h2⟩ := ih (fun Y hY => h Y (List.mem_cons_of_mem X hY))
    have hp := List.length_pos_iff.mpr (h X (by simp))
    simp only [countAt,total,List.filter_cons,decide_eq_true_eq,List.length_cons,
      List.map_cons,List.sum_cons] at h1 h2 ⊢
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

private theorem single_slot {s : State} {A : Int} {N i : Nat}
    (h₀ : s.pos.1 < A) (hw : ∀ p : Point, A ≤ p.1 → s.board p = false)
    (hd : DistinctThrough s A N) (hi : i≤N) {xs : List Int}
    (hn : xs.Nodup) (hx : ∀ X ∈ xs, A≤X) : (countAt s i 1 xs).length ≤ 1 := by
  refine slot_bound h₀ hw hd hi (F := [[0]]) (by simp) (List.filter_sublist.nodup hn) ?_
  intro X hX
  obtain ⟨hm,he⟩ := counted hX
  obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp he
  exact ⟨hx _ hm,by simp [shape,ha,normalized]⟩

theorem small_depth_reach {s : State} {A : Int} {N i : Nat}
    (h₀ : s.pos.1 < A) (hw : ∀ p : Point, A ≤ p.1 → s.board p = false)
    (hd : DistinctThrough s A N) (hi : i≤N) :
    6*reach s A i ≤ i+5 ∧
    ∃ r : Nat, r*r ≤ i ∧ 10*reach s A i ≤ i+9+4*r := by
  let xs := (List.range (reach s A i)).map fun j : Nat => A+j
  have hn : xs.Nodup :=
    List.nodup_iff_pairwise_ne.mpr ((List.nodup_iff_pairwise_ne.mp List.nodup_range).map
      (fun j : Nat => A+j) (fun _ _ h => by omega))
  have hx : ∀ X ∈ xs, A ≤ X ∧ X ≤ (run s i).pos.1 := by
    intro X h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp hj
    unfold reach at this
    omega
  have h1 := single_slot h₀ hw hd hi hn (fun X h => (hx X h).1)
  let r := (countAt s i 2 xs).length
  have h2 : r*r ≤ i := by
    by_cases hp : r=0
    · simp [hp]
    have ht := twin_quadratic h₀ hw hd hi (xs := countAt s i 2 xs)
      (List.filter_sublist.nodup hn) (show 0<r by omega)
      (fun X hx' => ⟨(hx X (counted hx').1).1,(counted hx').2⟩)
    change r*r+4 ≤ i+r%2 at ht
    omega
  have hp := clipped_flux (s := s) i hn (fun X h => (hx X h).1)
  obtain ⟨hc,hc'⟩ := first_three (s := s) (i := i) (xs := xs) (by
    intro X h
    obtain ⟨ha,he⟩ := hx X h
    exact reached_occupied (Int.lt_of_lt_of_le h₀ ha) ⟨i,Nat.le_refl _,he⟩)
  have he : xs.length=reach s A i := by simp [xs]
  exact ⟨by split at hp <;> omega,r,h2,by split at hp <;> omega⟩

private def short (s : State) (i k : Nat) (xs : List Int) :=
  xs.filter (fun X => decide ((stack X s i).length≤k))

private theorem first_two {s : State} {i : Nat} {xs : List Int}
    (h : ∀ X∈xs, stack X s i ≠ []) (k : Nat) :
    (k+1)*xs.length ≤ total s i xs + (countAt s i 1 xs).length +
      (k-1)*(short s i k xs).length := by
  induction xs with
  | nil => simp [countAt,short]
  | cons X xs ih =>
    have ht := ih (fun Y hY => h Y (List.mem_cons_of_mem X hY))
    have hp := List.length_pos_iff.mpr (h X (by simp))
    simp only [countAt,short,total,List.filter_cons,decide_eq_true_eq,List.length_cons,
      List.map_cons,List.sum_cons,Nat.mul_succ] at ht ⊢
    split <;> split <;> (try simp only [List.length_cons,Nat.mul_succ]) <;> omega

/-- Refined charge: even a cut with an expired or surviving short
record accounts for at least two actual entries, except for one cut. -/
theorem adjusted_reach {s : State} {A : Int} {N i k C : Nat}
    (h₀ : s.pos.1 < A) (hw : ∀ p : Point, A ≤ p.1 → s.board p = false)
    (hd : DistinctThrough s A N) (hi : i≤N) (hc : k≤C) :
    ∃ u v : Nat, C*C*u ≤ k*N ∧ v ≤ k*capacity C (k-1) ∧
      (4*k+2)*reach s A i ≤ N+5+4*(k-1)*(u+v) := by
  let xs := (List.range (reach s A i)).map fun j : Nat => A+j
  have hn : xs.Nodup :=
    List.nodup_iff_pairwise_ne.mpr ((List.nodup_iff_pairwise_ne.mp List.nodup_range).map
      (fun j : Nat => A+j) (fun _ _ h => by omega))
  have hx : ∀ X ∈ xs, A ≤ X ∧ X ≤ (run s i).pos.1 := by
    intro X h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp hj
    unfold reach at this
    omega
  have h1 := single_slot h₀ hw hd hi hn (fun X h => (hx X h).1)
  have hn' : (short s i k xs).Nodup := List.filter_sublist.nodup hn
  obtain ⟨u,v,hu,hv,hl⟩ := short_accounts h₀ hw hd hi hc hn' (by
    intro X h
    obtain ⟨hm,he⟩ := List.mem_filter.mp h
    obtain ⟨ha,hr⟩ := hx X hm
    exact ⟨ha,⟨i,Nat.le_refl _,hr⟩,of_decide_eq_true he⟩)
  refine ⟨u,v,Nat.le_trans hu (Nat.mul_le_mul_left _ hi),hv,?_⟩
  have hp := clipped_flux (s := s) i hn (fun X h => (hx X h).1)
  have ht := first_two (s := s) (i := i) (xs := xs) (by
    intro X h
    obtain ⟨ha,he⟩ := hx X h
    exact reached_occupied (Int.lt_of_lt_of_le h₀ ha) ⟨i,Nat.le_refl _,he⟩) k
  have he : xs.length=reach s A i := by simp [xs]
  rw [he,hl,Nat.succ_mul] at ht
  rw [Nat.add_mul,Nat.mul_assoc 4 k,Nat.mul_assoc 4 (k-1)]
  split at hp <;> omega

end LangtonsAnt.FinitePassage

#print axioms LangtonsAnt.FinitePassage.small_depth_reach
#print axioms LangtonsAnt.FinitePassage.adjusted_reach
