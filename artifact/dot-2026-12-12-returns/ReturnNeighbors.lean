import LangtonsAnt

/-!
# Recurrent cells and two-neighbor closure

A recurrent cell has at least three recurrent nearest neighbors. The
argument is local: at late visits, all nonrecurrent neighbors have been
vacated. Both colors still occur, with the same arrival axis. The four
incidences of two such visits use at least three distinct neighbors.

No finiteness, support, or confinement assumption is required.
-/
namespace LangtonsAnt.Returns

def Often (s : State) (p : Point) : Prop := Recurrent (fun n => (run s n).pos) p

def Quiet (s : State) (p : Point) : Prop := ¬ Often s p

theorem Quiet.eventual {s : State} {p : Point} (h : Quiet s p) :
    ∃ T : Nat, ∀ n ≥ T, (run s n).pos ≠ p := by
  simpa only [Quiet,Often,Recurrent,Classical.not_forall,not_exists,not_and] using h

theorem Often.either_color {s : State} {p : Point} (h : Often s p) (T : Nat) (c : Bool) :
    ∃ n ≥ T, (run s n).pos = p ∧ (run s n).board p = c := by
  apply Classical.byContradiction
  intro hn
  apply recurrent_not_fixed_color s p h T (!c)
  intro n ht hp
  have hne : (run s n).board p ≠ c := fun hc => hn ⟨n,ht,hp,hc⟩
  cases c <;> cases hc : (run s n).board p <;> simp_all

/-- Taxicab distance. -/
def gap (p q : Point) : Nat := (p.1-q.1).natAbs + (p.2-q.2).natAbs

theorem gap_comm (p q : Point) : gap p q = gap q p := by unfold gap;omega

theorem gap_one {p q : Point} (h : gap p q = 1) : ∃ d, move p d = q := by
  unfold gap at h
  by_cases hx : p.1 < q.1
  · exact ⟨.east,by apply Prod.ext <;> simp only [move] <;> omega⟩
  by_cases hx' : q.1 < p.1
  · exact ⟨.west,by apply Prod.ext <;> simp only [move] <;> omega⟩
  by_cases hy : p.2 < q.2
  · exact ⟨.north,by apply Prod.ext <;> simp only [move] <;> omega⟩
  · exact ⟨.south,by apply Prod.ext <;> simp only [move] <;> omega⟩

/-- A predicate closed under the two-neighbor bootstrap rule. -/
def Closed (S : Point → Prop) : Prop :=
  ∀ ⦃p a b : Point⦄, a ≠ b → gap p a = 1 → gap p b = 1 → S a → S b → S p

private theorem three_sides (d e a b : Direction) (hax : d.horizontal = e.horizontal)
    (hne : a ≠ b)
    (hd₁ : d.right.right ≠ a) (hd₂ : d.right.right ≠ b)
    (hd₃ : d.right ≠ a) (hd₄ : d.right ≠ b)
    (he₁ : e.right.right ≠ a) (he₂ : e.right.right ≠ b)
    (he₃ : e.left ≠ a) (he₄ : e.left ≠ b) : False := by
  cases d <;> cases e <;> simp only [Direction.horizontal,Direction.right,Direction.left] at *
  all_goals cases a <;> cases b <;> contradiction

private theorem avoid_direction {s : State} {p : Point} {a : Direction} {T n : Nat}
    (h : ∀ j ≥ T, (run s j).pos ≠ move p a)
    (hn : T+1 ≤ n) (hp : (run s n).pos = p) :
    (run s n).dir.right.right ≠ a ∧ turn ((run s n).board p) (run s n).dir ≠ a := by
  constructor
  · intro he
    obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
    apply h k (by omega)
    rw [← he,← hp]
    change (run s k).pos =
      move (move (run s k).pos (run s (k+1)).dir) (run s (k+1)).dir.right.right
    cases (run s (k+1)).dir <;> simp [move,Direction.right]
  · intro he
    apply h (n+1) (by omega)
    simp only [run_succ,step,hp,he]

/-- Equivalently, every recurrent cell has at most one nonrecurrent neighbor. -/
theorem quiet_closed (s : State) : Closed (Quiet s) := by
  intro p a b hne ha hb hqa hqb hr
  obtain ⟨d,rfl⟩ := gap_one ha
  obtain ⟨e,rfl⟩ := gap_one hb
  obtain ⟨T,hT⟩ := hqa.eventual
  obtain ⟨U,hU⟩ := hqb.eventual
  obtain ⟨i,hi,hp,hc⟩ := hr.either_color (T+U+1) false
  obtain ⟨j,hj,hq,hc'⟩ := hr.either_color (T+U+1) true
  obtain ⟨hdi,hd'⟩ := avoid_direction hT (by omega) hp
  obtain ⟨hei,he'⟩ := avoid_direction hU (by omega) hp
  obtain ⟨hdj,hd''⟩ := avoid_direction hT (by omega) hq
  obtain ⟨hej,he''⟩ := avoid_direction hU (by omega) hq
  rw [hc] at hd' he'
  rw [hc'] at hd'' he''
  exact three_sides _ _ d e (same_cell_same_axis s (hp.trans hq.symm))
    (fun h => hne (congrArg (move p) h)) hdi hei hd' he' hdj hej hd'' he''

end LangtonsAnt.Returns
