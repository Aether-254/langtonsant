import StripFourBound

namespace LangtonsAnt.StripFour

theorem word_length_step (X Y : Int) (s : State) (n : Nat) :
    (word X Y s (n+1)).length = (word X Y s n).length +
      if cross Y (run s n).pos.2 (run s (n+1)).pos.2 then 1 else 0 := by
  induction n generalizing s with
  | zero =>
    by_cases h : cross Y s.pos.2 (step s).pos.2 <;> simp [word,h,run]
  | succ n ih =>
    have he : run s (n+1)=run (step s) n := by
      rw [show n+1=1+n by omega,run_add]
      rfl
    have hf : run s (n+1+1)=run (step s) (n+1) := by
      rw [show n+1+1=1+(n+1) by omega,run_add]
      rfl
    by_cases h : cross Y s.pos.2 (step s).pos.2
    · rw [word_cross h,word_cross h,List.length_cons,List.length_cons,he,hf,ih]
      omega
    · rw [word_same h,word_same h,he,hf,ih]

theorem word_length_mono (X Y : Int) (s : State) {n m : Nat} (hn : n≤m) :
    (word X Y s n).length≤(word X Y s m).length := by
  induction m with
  | zero =>
    have he : n=0 := by omega
    subst n
    exact Nat.le_refl _
  | succ m ih =>
    by_cases he : n=m+1
    · subst n
      exact Nat.le_refl _
    · rw [word_length_step]
      have h := ih (by omega)
      omega

private theorem monotone_stabilizes (f : Nat→Nat) (B : Nat)
    (hm : ∀ i j, i≤j → f i≤f j) (hb : ∀ i, f i≤B) :
    ∃ T, ∀ n≥T, f n=f T := by
  induction B with
  | zero => exact ⟨0,fun n _ => by have := hb n; have := hb 0; omega⟩
  | succ B ih =>
    by_cases ha : ∃ t, f t=B+1
    · obtain ⟨t,ht⟩ := ha
      exact ⟨t,fun n hn => by have := hm t n hn; have := hb n; omega⟩
    · apply ih
      intro n
      have h := hb n
      have he : f n≠B+1 := fun he => ha ⟨n,he⟩
      omega

def Forever (X : Int) (s : State) : Prop :=
  ∀ i, X ≤ (run s i).pos.1 ∧ (run s i).pos.1 ≤ X+3

theorem cut_quiet (s : State) (X Y : Int) (h : Forever X s) :
    ∃ T, ∀ n≥T, ¬cross Y (run s n).pos.2 (run s (n+1)).pos.2 := by
  obtain ⟨T,hT⟩ := monotone_stabilizes (fun n => (word X Y s n).length) 21
    (fun _ _ => word_length_mono X Y s) (fun n => crossings (fun i _ => h i) Y)
  refine ⟨T,fun n hn hc => ?_⟩
  have h₁ := hT n hn
  have h₂ := hT (n+1) (by omega)
  change (word X Y s n).length=(word X Y s T).length at h₁
  change (word X Y s (n+1)).length=(word X Y s T).length at h₂
  rw [word_length_step,ite_eq_left hc] at h₂
  omega

theorem eventual_side (s : State) (X Y : Int) (h : Forever X s) :
    (∃ T, ∀ n≥T, (run s n).pos.2<Y) ∨ (∃ T, ∀ n≥T, Y≤(run s n).pos.2) := by
  obtain ⟨T,hT⟩ := cut_quiet s X Y h
  have side (k : Nat) : (run s (T+k)).pos.2 < Y ↔ (run s T).pos.2<Y := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := hT (T+k) (by omega)
      unfold cross at hh
      change (run s (T+k+1)).pos.2<Y ↔ _
      omega
  by_cases he : (run s T).pos.2<Y
  · exact .inl ⟨T,fun n hn => by
      have h := (side (n-T)).2 he
      simpa only [show T+(n-T)=n by omega] using h⟩
  · exact .inr ⟨T,fun n hn => by
      have hs := side (n-T)
      rw [show T+(n-T)=n by omega] at hs
      omega⟩

private theorem no_eventual_rectangle (s : State) (X B : Int) (H T : Nat)
    (hH : 0<H) (h : Forever X s) :
    ¬ (∀ n≥T, B≤(run s n).pos.2 ∧ (run s n).pos.2<B+(H:Int)) := by
  intro hh
  obtain ⟨i,_,he⟩ := escape (run s T) X B H hH
  rw [← run_add] at he
  have h₁ := h (T+i)
  have h₂ := hh (T+i) (by omega)
  omega

/-- Even for an arbitrary infinite board, a path confined forever to
four columns eventually escapes toward one end, not both. -/
theorem one_end (s : State) (X : Int) (h : Forever X s) :
    (∀ Y : Int, ∃ T, ∀ n≥T, (run s n).pos.2<Y) ∨
      (∀ Y : Int, ∃ T, ∀ n≥T, Y≤(run s n).pos.2) := by
  rcases eventual_side s X 0 h with ⟨T,hT⟩|⟨T,hT⟩
  · left
    intro Y
    rcases eventual_side s X Y h with hl|⟨U,hU⟩
    · exact hl
    · have hh := hT (T+U) (by omega)
      have hu := hU (T+U) (by omega)
      exact (no_eventual_rectangle s X Y (-Y).toNat (T+U) (by omega) h
        (fun n hn => by
          have ha := hT n (by omega)
          have hb := hU n (by omega)
          omega)).elim
  · right
    intro Y
    rcases eventual_side s X Y h with ⟨U,hU⟩|hr
    · have hh := hT (T+U) (by omega)
      have hu := hU (T+U) (by omega)
      exact (no_eventual_rectangle s X 0 Y.toNat (T+U) (by omega) h
        (fun n hn => by
          have ha := hT n (by omega)
          have hb := hU n (by omega)
          omega)).elim
    · exact hr

theorem eventual_one_end (s : State) (X : Int) (T : Nat)
    (h : ∀ i≥T, X≤(run s i).pos.1 ∧ (run s i).pos.1≤X+3) :
    (∀ Y : Int, ∃ U, ∀ n≥U, (run s n).pos.2<Y) ∨
      (∀ Y : Int, ∃ U, ∀ n≥U, Y≤(run s n).pos.2) := by
  have h' : Forever X (run s T) := by
    intro i
    rw [← run_add]
    exact h (T+i) (by omega)
  rcases one_end (run s T) X h' with h₁|h₂
  · left
    intro Y
    obtain ⟨U,hU⟩ := h₁ Y
    refine ⟨T+U,fun n hn => ?_⟩
    have hh := hU (n-T) (by omega)
    rw [← run_add,show T+(n-T)=n by omega] at hh
    exact hh
  · right
    intro Y
    obtain ⟨U,hU⟩ := h₂ Y
    refine ⟨T+U,fun n hn => ?_⟩
    have hh := hU (n-T) (by omega)
    rw [← run_add,show T+(n-T)=n by omega] at hh
    exact hh

#print axioms cut_quiet
#print axioms eventual_side
#print axioms one_end
#print axioms eventual_one_end

end LangtonsAnt.StripFour
