import BasinShelfTwin

/-!
# What delaying an endpoint until after the target would require

These conclusions are forced if no nine-unit pair is yet available
in the prefix. In particular both high contacts have already been
seen, their low partners must occur strictly later, and both columns
have narrower prefix intervals. Both signs of the original cone
test supply the additional western contact.
-/
namespace LangtonsAnt.Basin.Cone.Shelf
open Grid

structure Delayed (s : State) (N : Nat) (q : Bool) (X y : Int) : Prop where
  top : Sample s N q X (y+9)
  upper : Sample s N q (X+1) (y+9)
  below : Sample s N q X (y+8)
  beside : Sample s N q (X+1) (y+8)
  left : ∀ z, Sample s N q X z → y+2≤z ∧ z≤y+9
  right : ∀ z, Sample s N q (X+1) z → y+1≤z ∧ z≤y+9
  previous : ∃ z, Sample s N q (X-1) z ∧ y+7≤z
  after : ∃ i j, N<i ∧ N<j ∧
    (run s i).pos=(X,sign q y) ∧ (run s j).pos=(X+1,sign q y)

variable {s : State} {N : Nat} {X y : Int} {q : Bool}

theorem opposite (tab : Closed 8 (!q)) (ht : Cape.Tight s) (e : Cape.Single s q X y)
    (he : X+12≤(run s N).pos.1) (hn : ¬Nine s N X) (hh : Sample s N q X (y+9)) :
    ∃ z, Sample s N q (X-1) z ∧ y+7≤z := by
  have hu : Sample s N (!q) X (-(y+9)) := by
    cases q <;> simpa [Sample,sign] using hh
  rcases alternative tab e.edge.side e.edge.blank he hu with ⟨z,hz,hz'⟩|hg
  · exact ⟨-z,by cases q <;> simpa [Sample,sign] using hz,by omega⟩
  exact False.elim (hn (hg.exact ht))

theorem delayed (tab : Checked) (ht : Cape.Tight s) (e : Cape.Single s q X y)
    (he : X+12≤(run s N).pos.1) (hn : ¬Nine s N X) : Delayed s N q X y := by
  obtain ⟨hh,hl⟩ := (early_or_delayed (tab q) ht e he).resolve_left hn
  obtain ⟨hu,hv,hw⟩ := rectangle ht e he hh
  have ht' := narrow_of_no_gap (fun hg => hn (hg.exact ht))
  have left (z) (hz : Sample s N q X z) : y+2≤z ∧ z≤y+9 := by
    have := e.interval hz.seen
    have h₀ : z≠y := fun he => hl (he ▸ hz)
    have h₁ : z≠y+1 := fun hz' => hl (second e he (hz' ▸ hz))
    omega
  have right (z) (hz : Sample s N q (X+1) z) : y+1≤z ∧ z≤y+9 := by
    have := ht.thin.signed e.flank hz.seen
    have hh' : y+9≤z+8 := by
      cases q
      · exact ht' (by omega) (by omega) hz hu
      have h : -(z)≤ -(y+9)+8 := ht' (by omega) (by omega) hu hz
      omega
    omega
  refine ⟨hh,hu,hv,hw,left,right,opposite (tab _) ht e he hn hh,?_⟩
  obtain ⟨i,hi⟩ := e.low
  obtain ⟨j,hj⟩ := e.flank
  refine ⟨i,j,?_,?_,hi,hj⟩
  · by_cases ht : N=i
    · rw [ht,hi] at he;dsimp at he;omega
    exact Nat.lt_of_not_ge fun hg => hl ⟨i,by omega,hi⟩
  by_cases ht : N=j
  · rw [ht,hj] at he;dsimp at he;omega
  apply Nat.lt_of_not_ge
  intro hg
  have := right y ⟨j,by omega,hj⟩
  omega

end LangtonsAnt.Basin.Cone.Shelf
