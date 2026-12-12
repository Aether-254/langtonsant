import MotifGrowth

/-!
# Reversible history and first returns on an arbitrary board

To evaluate the sign potential at *both* endpoints of a segment we need
13 incoming signs, even before time zero.  Recovering them by actual
inverse steps entails no periodicity, support or history assumption.
-/

namespace LangtonsAnt.S120.Dwell
open Incidence

variable {t : Bool} {a b : State}

def retreat (p : Point) : Direction → Point
  | .north => (p.1, p.2 - 1)
  | .east  => (p.1 - 1, p.2)
  | .south => (p.1, p.2 + 1)
  | .west  => (p.1 + 1, p.2)

theorem move_retreat (p : Point) (d : Direction) : move (retreat p d) d = p := by
  cases d <;> simp [retreat, move] <;> omega

theorem retreat_move (p : Point) (d : Direction) : retreat (move p d) d = p := by
  cases d <;> simp [retreat, move] <;> omega

def unstep (s : State) : State :=
  let p := retreat s.pos s.dir
  ⟨flip s.board p, p, turn (s.board p) s.dir⟩

theorem turn_cancel (c : Bool) (d : Direction) : turn (!c) (turn c d) = d := by
  cases c <;> cases d <;> rfl

@[simp] theorem step_unstep (s : State) : step (unstep s) = s := by
  simp only [unstep, step, flip_twice, flip_same, turn_cancel, move_retreat]

@[simp] theorem unstep_step (s : State) : unstep (step s) = s := by
  simp only [unstep, step, retreat_move, flip_twice, flip_same, turn_cancel]

def up (t : Bool) (s : State) := Motif.sign t (step s).dir

theorem predict_read (t : Bool) (s : State) :
    Motif.predict t s.dir (up t s) = s.board s.pos := by
  unfold up step
  cases t <;> cases s.dir <;> cases s.board s.pos <;> rfl

theorem advance_read (t : Bool) (s : State) :
    Motif.advance t s.dir (up t s) = (step s).dir := by
  rw [Motif.advance, predict_read]
  rfl

def follows (t : Bool) (s : State) : List Bool → State → Prop
  | [], z => s = z
  | x :: xs, z => up t s = x ∧ follows t (step s) xs z

theorem follows_snoc {xs : List Bool} (hf : follows t a xs b) (x : Bool)
    (hx : up t b = x) : follows t a (xs ++ [x]) (step b) := by
  induction xs generalizing a with
  | nil => change a = b at hf; subst a; exact ⟨hx, rfl⟩
  | cons _ _ ih => exact ⟨hf.1, ih hf.2⟩

theorem follows_spec {xs : List Bool} (hf : follows t a xs b) :
    Motif.finalDir t a.dir xs = b.dir ∧
    UnitDiagonal.walk a.pos (Motif.moves t a.dir xs) = b.pos := by
  induction xs generalizing a with
  | nil => change a = b at hf; subst a; exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨he, hf⟩ := hf
    subst x
    rw [Motif.finalDir, Motif.moves, advance_read, UnitDiagonal.walk]
    exact ih hf

/-- No visit to the observed cell before the end means no change there. -/
theorem unchanged {xs : List Bool} (hf : follows t a xs b) (p : Point)
    (hn : ∀ k, k < (Motif.moves t a.dir xs).length →
      UnitDiagonal.walk a.pos ((Motif.moves t a.dir xs).take k) ≠ p) :
    b.board p = a.board p := by
  induction xs generalizing a with
  | nil => change a = b at hf; rw [hf]
  | cons x xs ih =>
    obtain ⟨he, hf⟩ := hf
    subst x
    rw [Motif.moves, advance_read, List.length_cons] at hn
    have hp : a.pos ≠ p := hn 0 (by omega)
    have hs : (step a).board p = a.board p := flip_other _ hp.symm
    refine (ih hf ?_).trans hs
    intro k hk
    have hc := hn (k+1) (by omega)
    rw [List.take_succ_cons, UnitDiagonal.walk] at hc
    exact hc

theorem follows_different {x : Bool} {xs : List Bool} (hf : follows t a (x :: xs) b)
    (hc : Motif.closes (Motif.moves t a.dir (x :: xs)) = true) :
    a.board a.pos ≠ b.board b.pos := by
  obtain ⟨hw, hn⟩ := (UnitDiagonal.firstReturn_iff _ _).mp (Motif.closes_spec hc a.pos)
  have hpos := (follows_spec hf).2.symm.trans hw
  obtain ⟨he, hf⟩ := hf
  subst x
  rw [Motif.moves, advance_read, List.length_cons] at hn
  have hu : b.board a.pos = (step a).board a.pos := by
    apply unchanged hf
    intro k hk
    have h := hn (k+1) (by omega) (by omega)
    rw [List.take_succ_cons, UnitDiagonal.walk] at h
    exact h
  rw [hpos, hu]
  change _ ≠ flip a.board a.pos a.pos
  simp

end LangtonsAnt.S120.Dwell
