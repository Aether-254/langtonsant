import PassageTree

/-!
# Exact finite losses up to any chosen depth

At level h count all fewer-than-h+2 stacks, and then integrate those
counts over h. A short stack only loses its own missing entries rather
than being charged as if its entire traffic were missing.
-/
namespace LangtonsAnt.FinitePassage.Catalogue

def fewCap (N : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => fewCap N k+branchCap N k

def deficit (N : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => deficit N k+fewCap N (k+1)

private def low (s : State) (N k : Nat) (xs : List Int) : List Int :=
  xs.filter (fun X => decide ((stack X s N).length≤k))

private def exactLevel (s : State) (N k : Nat) (xs : List Int) : List Int :=
  xs.filter (fun X => decide ((stack X s N).length=k+1))

private def missing (s : State) (N k : Nat) (xs : List Int) : Nat :=
  (xs.map (fun X => k+1-(stack X s N).length)).sum

private theorem low_step (s : State) (N k : Nat) (xs : List Int) :
    (low s N (k+1) xs).length=(low s N k xs).length+(exactLevel s N k xs).length := by
  induction xs with
  | nil => simp [low,exactLevel]
  | cons X xs ih =>
    simp only [low,exactLevel,List.filter_cons,decide_eq_true_eq] at ih ⊢
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

private theorem missing_floor (s : State) (N k : Nat) (xs : List Int) :
    (k+1)*xs.length ≤ total s N xs + missing s N k xs := by
  induction xs with
  | nil => simp [total,missing]
  | cons X xs ih =>
    simp only [total,missing,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at ih ⊢
    omega

private theorem missing_step (s : State) (N k : Nat) (xs : List Int) :
    missing s N (k+1) xs=missing s N k xs+(low s N (k+1) xs).length := by
  induction xs with
  | nil => simp [low,missing]
  | cons X xs ih =>
    simp only [low,missing,List.map_cons,List.sum_cons,List.filter_cons,decide_eq_true_eq] at ih ⊢
    split <;> (try simp only [List.length_cons]) <;> omega

private theorem base {s : State} {N : Nat} {xs : List Int}
    (hx : ∀ X∈xs, stack X s N≠[]) :
    (low s N 0 xs).length=0 ∧ missing s N 0 xs=0 := by
  induction xs with
  | nil => simp [low,missing]
  | cons X xs ih =>
    have ht := ih (fun Y hY => hx Y (List.mem_cons_of_mem X hY))
    have he := List.length_pos_iff.mpr (hx X (by simp))
    simp only [low,missing,List.map_cons,List.sum_cons,List.filter_cons,decide_eq_true_eq] at ht ⊢
    split <;> omega

/-- Family charge without an alphabet, spacing assumption or minimum
time horizon. The family may be an arbitrary subset of attained cuts. -/
theorem paid {s : State} {A : Int} {M N : Nat}
    (h₀ : s.pos.1<A) (hw : ∀ p : Point, A≤p.1 → s.board p=false)
    (hd : DistinctThrough s A M) (hi : N≤M) {xs : List Int} (hn : xs.Nodup)
    (hx : ∀ X∈xs, A≤X ∧ ∃ t≤N, X≤(run s t).pos.1) (k : Nat) :
    (k+1)*xs.length≤total s N xs+deficit N k := by
  have h0 := base (s := s) (N := N) (xs := xs) (by
    intro X h
    obtain ⟨ha,hr⟩ := hx X h
    exact reached_occupied (Int.lt_of_lt_of_le h₀ ha) hr)
  have hl (j : Nat) : (low s N j xs).length≤fewCap N j := by
    induction j with
    | zero => rw [h0.1,fewCap];exact Nat.le_refl _
    | succ j ih =>
      rw [low_step,fewCap]
      refine Nat.add_le_add ih (level_cap h₀ hw hd hi (List.filter_sublist.nodup hn) ?_)
      intro X h
      obtain ⟨hx',he⟩ := List.mem_filter.mp h
      exact ⟨(hx X hx').1,of_decide_eq_true he⟩
  have hm : missing s N k xs≤deficit N k := by
    induction k with
    | zero => rw [h0.2,deficit];exact Nat.le_refl _
    | succ k ih => rw [missing_step,deficit];exact Nat.add_le_add ih (hl _)
  exact Nat.le_trans (missing_floor _ _ _ _) (Nat.add_le_add_left hm _)

end LangtonsAnt.FinitePassage.Catalogue

#print axioms LangtonsAnt.FinitePassage.Catalogue.paid
