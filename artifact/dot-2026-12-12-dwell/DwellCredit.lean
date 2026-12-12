import DwellSize

/-!
# A site ledger for arbitrary initial and final boards

At a fixed cell the turn producing a projected bend has a fixed colour,
by axis parity. Signed bend surplus is the exact loss of a binary
credit at that cell. Only endpoint differences matter, not how many
times the site has been revisited during the segment.
-/

namespace LangtonsAnt.S120.Dwell
open Incidence

def favorable (s : State) (p : Point) := decide (weight p % 2 = axisParity s)

theorem favorable_here (s : State) : favorable s s.pos = !s.dir.horizontal := by
  unfold favorable axisParity
  cases s.dir.horizontal
  · simp
  · simp only [ite_true, Bool.not_true]
    apply decide_eq_false
    omega

def credit (s : State) (p : Point) : Int := if s.board p = favorable s p then 1 else 0

def gain (t : Bool) (s : State) : Int := if Motif.sign t s.dir = up t s then -1 else 1

theorem gain_here (t : Bool) (s : State) :
    gain t s = if s.board s.pos = favorable s s.pos then 1 else -1 := by
  rw [favorable_here]
  unfold gain up step
  cases t <;> cases s.dir <;> cases s.board s.pos <;> rfl

theorem credit_step (t : Bool) (s : State) (p : Point) :
    (if s.pos = p then gain t s else 0) + credit (step s) p = credit s p := by
  have hf : favorable (step s) p = favorable s p := by unfold favorable; rw [axisParity_step]
  have hs : (step s).board = flip s.board s.pos := rfl
  rw [credit, credit, hf, hs]
  by_cases hp : s.pos = p
  · subst p
    rw [ite_eq_left rfl, gain_here, flip_same]
    cases s.board s.pos <;> cases favorable s s.pos <;> rfl
  · rw [ite_eq_right hp, flip_other _ (Ne.symm hp), Int.zero_add]

theorem credit_run (t : Bool) (s : State) (p : Point) (N : Nat) :
    Motif.total N (fun i => if (run s i).pos = p then gain t (run s i) else 0) =
      credit s p - credit (run s N) p := by
  induction N with
  | zero => simp [Motif.total]
  | succ N ih =>
    have h := credit_step t (run s N) p
    rw [Motif.total, ih, run_succ]
    omega

theorem credit_eq {s : State} {p : Point} {N : Nat}
    (h : s.board p = (run s N).board p) : credit s p = credit (run s N) p := by
  unfold credit favorable
  rw [axisParity_run, h]

def gained (s : State) (N : Nat) (p : Point) : Prop :=
  credit (run s N) p < credit s p

/-- We only need to cover cells whose credit dropped. A bound on all
changed cells is sufficient but can be much larger. -/
def Covers (s : State) (N R : Nat) : Prop :=
  ∀ L : Int, ∃ f : Nat → Int, ∀ p : Point, weight p = L → gained s N p → ∃ j < R, p.1 = f j

theorem changed_of_gained {s : State} {N : Nat} {p : Point} (h : gained s N p) :
    s.board p ≠ (run s N).board p := by
  intro he
  unfold gained at h
  rw [credit_eq he] at h
  omega

theorem covers_of_changes {s : State} {N R : Nat}
    (h : ∀ L : Int, ∃ f : Nat → Int, ∀ p : Point, weight p = L →
      s.board p ≠ (run s N).board p → ∃ j < R, p.1 = f j) :
    Covers s N R := by
  intro L
  obtain ⟨f, hf⟩ := h L
  exact ⟨f, fun p hp hg => hf p hp (changed_of_gained hg)⟩

theorem unvisited {s : State} {N : Nat} {p : Point}
    (h : ∀ i, i < N → (run s i).pos ≠ p) : s.board p = (run s N).board p := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [run_succ]
    change s.board p = flip (run s N).board (run s N).pos p
    rw [flip_other _ (h N (by omega)).symm]
    exact ih fun i hi => h i (by omega)

theorem covers_of_range {s : State} {N R : Nat} {X : Int}
    (h : ∀ i, i < N → X ≤ (run s i).pos.1 ∧ (run s i).pos.1 < X + R) :
    Covers s N R := by
  apply covers_of_changes
  intro L
  refine ⟨fun j => X + j, ?_⟩
  intro p _ hp
  by_cases hex : ∃ i < N, (run s i).pos = p
  · obtain ⟨i, hi, he⟩ := hex
    have hx := h i hi
    rw [he] at hx
    exact ⟨(p.1 - X).toNat, by omega, by dsimp; omega⟩
  · exact (hp (unvisited fun i hi he => hex ⟨i, hi, he⟩)).elim

end LangtonsAnt.S120.Dwell
