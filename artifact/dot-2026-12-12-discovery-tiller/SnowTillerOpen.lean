import SnowTillerWindow

/-!
# Short openings at times one and two

The pair of triples beginning at 2 and 7 need not leave
the usual fourth old hit. They land on the initial head
at 12, however, so no exceptional hit is left afterward.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Wake.Tiller
open Ink Survey Squall Shoal Gust Breaker

variable {s : State} {i j T : Nat}

theorem distance (h : i<j) (he : (run s i).pos=(run s j).pos) : i+4≤j := by
  have flip (k : Nat) :
      (run s (k+1)).dir.horizontal=(!(run s k).dir.horizontal) := by
    change (turn (readColor s k) (run s k).dir).horizontal=_
    cases readColor s k <;> cases (run s k).dir <;> rfl
  have ha := same_cell_same_axis s he
  have two (p : Point) (d : Direction) (c : Bool) :
      p≠move (move p d) (turn c d) := by
    cases p
    cases c <;> cases d <;> simp [move,turn,Direction.right,Direction.left] <;> omega
  rcases (show j=i+1 ∨ j=i+2 ∨ j=i+3 ∨ i+4≤j by omega) with rfl|rfl|rfl|hl
  · rw [flip] at ha
    simp at ha
  · exact (two (run s i).pos (run s (i+1)).dir (readColor s (i+1)) he).elim
  · rw [show i+3=i+1+1+1 by omega,flip,flip,flip,Bool.not_not] at ha
    simp at ha
  exact hl

theorem early (s : State) (h : i≤3) : First s i := by
  intro k hk he
  have := distance hk he
  omega

private theorem back (hm : marks s 1 3=0) : (run s 4).pos=s.pos := by
  have square (p : Point) (d : Direction) :
      move (move (move (move p d) d.right) d.right.right) d.right.right.right=p := by
    cases p
    cases d <;> simp [move,Direction.right] <;> omega
  have w (j : Nat) (ha : 1≤j) (hb : j≤3) : readColor s j=false :=
    white hm ha (by omega) (early _ hb)
  have a : (run s 1).pos=move s.pos (run s 1).dir := rfl
  obtain ⟨b,x⟩ := right_step (w 1 (by omega) (by omega))
  obtain ⟨c,y⟩ := right_step (w 2 (by omega) (by omega))
  obtain ⟨d,_⟩ := right_step (w 3 (by omega) (by omega))
  rw [d,c,y,b,x,a]
  exact square _ _

theorem one (s : State) (n : Nat) :
    2*gain s 1 n≤n+4*marks s 1 n+6 := by
  have hn := Survey.price s 1 n
  by_cases hl : n≤4
  · omega
  have h : 4≤n := by omega
  rw [split_gain s 1 h,split_marks s 1 h]
  by_cases hm : marks s 1 3=0
  · have he := back hm
    have hr : Regular s (1+4) (n-4) := past_root (by omega) he (by omega)
    have := regular (by omega) hr
    have ho : ¬First s 4 := fun hf => hf 0 (by omega) he.symm
    have hg : gain s 1 4≤3 := by
      have := Survey.price s 1 4
      exact Nat.le_of_not_gt fun hx => ho (full (by omega : gain s 1 4=4) (by omega) (by omega))
    omega
  have := split_marks s 1 (by omega : 3≤4)
  have := window (T:=1+4) (by omega) s (n-4)
  have := Survey.price s 1 4
  omega

private theorem paired (h : Triple s 2) (h' : Triple s 7) (n : Nat) :
    2*gain s 2 n≤n+4*marks s 2 n+6 := by
  have he : (run s 12).pos=s.pos := pair (by omega : 2≤2) h h'
  have hv : gain s 2 11≤6 := by
    obtain ⟨_,x,y⟩ := burst_end (by omega) h
    obtain ⟨_,z,w⟩ := burst_end (by omega) h'
    have h₁ := old x
    have h₂ := old y
    have h₃ := old z
    have h₄ := old w
    have h₅ := old (show ¬First s 12 from fun hf => hf 0 (by omega) he.symm)
    have h₆ := gap s 2 3
    have h₇ := gap s 7 3
    unfold gain
    simp only [Nat.reduceAdd] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ ⊢
    omega
  by_cases hn : n≤11
  · have := split_gain s 2 hn
    have := Survey.price s 2 n
    omega
  have hi : 11≤n := by omega
  have hr : Regular s (2+11) (n-11) := past_root (by omega) he (by omega)
  have := regular (by omega) hr
  rw [split_gain s 2 hi,split_marks s 2 hi]
  omega

theorem two (s : State) (n : Nat) :
    2*gain s 2 n≤n+4*marks s 2 n+6 := by
  have hn := Survey.price s 2 n
  by_cases hl : n≤5
  · omega
  have h : 3≤n := by omega
  by_cases hm : marks s 2 3=0
  case neg =>
    rw [split_gain s 2 h,split_marks s 2 h]
    have := Survey.price s 2 3
    have := window (T:=2+3) (by omega) s (n-3)
    omega
  by_cases h₄ : First s 4
  case neg =>
    have he : (run s 4).pos=s.pos := by
      apply Classical.byContradiction
      intro hx
      apply h₄
      intro j hj hj'
      have hk := distance hj hj'
      rw [show j=0 by omega] at hj'
      exact hx hj'.symm
    have hv : gain s 2 3≤2 := by
      have := Survey.price s 2 3
      exact Nat.le_of_not_gt fun hx => h₄ (full (by omega : gain s 2 3=3) (by omega) (by omega))
    have hr : Regular s (2+3) (n-3) := past_root (by omega) he (by omega)
    have := regular (by omega) hr
    rw [split_gain s 2 h,split_marks s 2 h]
    omega
  have w (i : Nat) (ha : 2≤i) (hb : i≤4) (hf : First s i) :=
    white hm ha (by omega) hf
  have h₂ : First s 2 := early s (by omega)
  have h₃ : First s 3 := early s (by omega)
  have hh : Triple s 2 := ⟨h₂,h₃,h₄,w 2 (by omega) (by omega) h₂,
    w 3 (by omega) (by omega) h₃,w 4 (by omega) (by omega) h₄⟩
  by_cases hx : Triple s 7
  · exact paired hh hx n
  have hd : Debt s (2+5) true :=
    fun _ _ => ⟨fun _ _ => (returns (t:=0) hh).2.2.2,fun h' => (hx h').elim⟩
  have hv : gain s 2 5≤3 := by
    obtain ⟨_,x,y⟩ := burst_end (by omega) hh
    have h₅ := old x
    have h₆ := old y
    have h₇ := gap s 2 3
    unfold gain
    simp only [Nat.reduceAdd] at h₅ h₆ h₇ ⊢
    omega
  have hr := extend (by omega) hd (n-5)
  have : due true=1 := rfl
  have hi : 5≤n := by omega
  rw [split_gain s 2 hi,split_marks s 2 hi]
  omega

#print axioms distance
#print axioms early
#print axioms one
#print axioms two
end LangtonsAnt.Oblique.Clock.Snow.Wake.Tiller
