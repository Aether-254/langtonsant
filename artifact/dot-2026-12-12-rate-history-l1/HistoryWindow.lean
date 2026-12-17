import HistoryLedger

/-!
# Telescoping Hamming distance, with a unique charge index for each discrepancy
-/
namespace LangtonsAnt.FinitePassage.Span.History

def defects (s : State) (p q : Box) (T n : Nat) :=
  (List.range n).filter (fun i => bit s p (T+i) != bit s q (T+i))

variable {s : State} {p q : Box} {T U t u : Nat}

theorem step_count (s : State) (p q : Box) (T n : Nat) :
    (defects s p q T (n+1)).length = (defects s p q T n).length+
      charge (bit s p (T+n)) (bit s q (T+n)) := by
  unfold defects
  rw [List.range_succ,List.filter_append,List.length_append]
  cases hp : bit s p (T+n) <;> cases hq : bit s q (T+n) <;>
    simp [hp,hq,charge]

theorem window (s : State) (p q : Box) (T n : Nat) :
    (defects s p q T n).length + distance s p q (T+n) = distance s p q T := by
  induction n with
  | zero => simp [defects]
  | succ n ih =>
    rw [step_count,←Nat.add_assoc T n 1]
    have hp := payment s p q (T+n)
    omega

theorem mono (s : State) (p q : Box) (h : t≤u) :
    distance s p q u≤distance s p q t := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  have := window s p q t n
  omega

theorem bound (s : State) (p q : Box) (T n : Nat) :
    (defects s p q T n).length≤gap p q := by
  have h := window s p q T n
  have h₁ := mono s p q (Nat.zero_le T)
  have h₂ := initial s p q
  omega

theorem drop (s : State) (p q : Box) (t : Nat) :
    bit s p t≠bit s q t ↔ distance s p q (t+1)<distance s p q t := by
  have h := payment s p q t
  by_cases he : bit s p t=bit s q t <;> simp [charge,he] at h ⊢ <;> omega

theorem index (h : T≤t) (he : bit s p t≠bit s q t) :
    0<distance s p q t ∧ distance s p q t≤distance s p q T ∧
      ∀ u>t, distance s p q u<distance s p q t := by
  have hh := (drop s p q t).mp he
  exact ⟨by omega,mono s p q h,fun _ hu => Nat.lt_of_le_of_lt (mono s p q hu) hh⟩

theorem injective (ht : bit s p t≠bit s q t) (hu : bit s p u≠bit s q u)
    (he : distance s p q t=distance s p q u) : t=u := by
  rcases Nat.lt_trichotomy t u with h|h|h
  · have := (index (Nat.zero_le t) ht).2.2 _ h;omega
  · exact h
  have := (index (Nat.zero_le u) hu).2.2 _ h;omega

end LangtonsAnt.FinitePassage.Span.History

#print axioms LangtonsAnt.FinitePassage.Span.History.step_count
#print axioms LangtonsAnt.FinitePassage.Span.History.window
#print axioms LangtonsAnt.FinitePassage.Span.History.mono
#print axioms LangtonsAnt.FinitePassage.Span.History.bound
#print axioms LangtonsAnt.FinitePassage.Span.History.drop
#print axioms LangtonsAnt.FinitePassage.Span.History.index
#print axioms LangtonsAnt.FinitePassage.Span.History.injective
