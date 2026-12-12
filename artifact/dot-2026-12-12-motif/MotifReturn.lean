import IncidenceFlux

/-!
# Sign motifs ruled out by the first-return rank law

The projected signs and one initial arrival heading determine all moves
and reads. This file proves a *generic* check for an impossible motif:
a physical first return whose two prescribed endpoint colours agree.
The motif is encoded newest first; it includes the sign just before
the return segment and the sign just after it. No width assumption.
-/

namespace LangtonsAnt.S120.Motif
open Incidence DiagonalMultipleLanes TwoCellDiagonal

variable {P i j m : Nat} {w : Nat → Bool} {t : Bool}

def sign (t : Bool) (d : Direction) := decide (orient t (layerDelta d) = 1)

def predict (t : Bool) (d : Direction) (v : Bool) := sign t (turn true d) == v

def advance (t : Bool) (d : Direction) (v : Bool) := turn (predict t d v) d

def moves (t : Bool) (d : Direction) : List Bool → List Direction
  | [] => []
  | b :: bs => advance t d b :: moves t (advance t d b) bs

def finalDir (t : Bool) (d : Direction) : List Bool → Direction
  | [] => d
  | b :: bs => finalDir t (advance t d b) bs

theorem sign_in (t : Bool) (w : Nat → Bool) (i : Nat) :
    sign t (inDir w i) = fromBelow t w i := by
  unfold sign fromBelow slope
  cases t <;> cases inDir w i <;> rfl

theorem sign_next (t : Bool) (h : ConsistentWord P w) (hi : i < P) :
    fromBelow t w (nextPhase P i) = upward t w i := by
  rw [← sign_in, inDir_nextPhase h.1 hi]
  rfl

theorem predict_read (t : Bool) (w : Nat → Bool) (i : Nat) :
    predict t (inDir w i) (upward t w i) = w i := by
  unfold upward slope outDir
  cases t <;> cases inDir w i <;> cases w i <;> rfl

theorem advance_read (t : Bool) (w : Nat → Bool) (i : Nat) :
    advance t (inDir w i) (upward t w i) = outDir w i := by
  rw [advance, predict_read]
  rfl

def follows (t : Bool) (P : Nat) (w : Nat → Bool) (i : Nat) : List Bool → Nat → Prop
  | [], j => i = j
  | b :: bs, j => upward t w i = b ∧ follows t P w (nextPhase P i) bs j

theorem follows_snoc {xs : List Bool} (hf : follows t P w i xs j) (b : Bool)
    (hb : upward t w j = b) : follows t P w i (xs ++ [b]) (nextPhase P j) := by
  induction xs generalizing i with
  | nil => change i = j at hf; subst i; exact ⟨hb, rfl⟩
  | cons x xs ih => exact ⟨hf.1, ih hf.2⟩

theorem mod_succ (P i r : Nat) :
    (nextPhase P i + r)%P = (i+(r+1))%P := by
  rw [nextPhase, Nat.mod_add_mod, show i+1+r = i+(r+1) by omega]

theorem follows_spec {xs : List Bool} (h : ConsistentWord P w)
    (hi : i < P) (hf : follows t P w i xs j) :
    let ds := moves t (inDir w i) xs
    (i + ds.length)%P = j ∧
    finalDir t (inDir w i) xs = inDir w j ∧
    ∀ r (hr : r < ds.length), outDir w ((i+r)%P) = ds[r] := by
  induction xs generalizing i with
  | nil =>
    change i = j at hf
    simp [moves, finalDir, hf.symm, Nat.mod_eq_of_lt hi]
  | cons x xs ih =>
    obtain ⟨he, hf⟩ := hf
    subst x
    obtain ⟨ha, hb, hc⟩ := ih (nextPhase_lt h.pos_period) hf
    have hs := inDir_nextPhase h.1 hi
    simp only [moves, finalDir, advance_read, ← hs, List.length_cons]
    refine ⟨(mod_succ P i _).symm.trans ha, hb, ?_⟩
    intro r hr
    cases r with
    | zero => simp [hs, Nat.mod_eq_of_lt hi]
    | succ r =>
      rw [← mod_succ, List.getElem_cons_succ]
      exact hc r (by omega)

theorem walk_shift (q p : Point) (ds : List Direction) :
    UnitDiagonal.walk (q.1 + p.1, q.2 + p.2) ds =
      (q.1 + (UnitDiagonal.walk p ds).1, q.2 + (UnitDiagonal.walk p ds).2) := by
  induction ds generalizing p with
  | nil => rfl
  | cons d ds ih =>
    have hmove : move (q.1+p.1, q.2+p.2) d = (q.1 + (move p d).1, q.2 + (move p d).2) := by
      cases d <;> simp [move, Prod.ext_iff] <;> omega
    rw [UnitDiagonal.walk, hmove, UnitDiagonal.walk, ih]

def closes (ds : List Direction) :=
  decide (UnitDiagonal.walk (0,0) ds = (0,0) ∧ (0,0) ∉ UnitDiagonal.interiorPts (0,0) ds)

theorem closes_spec {ds : List Direction} (hc : closes ds = true)
    (q : Point) : UnitDiagonal.FirstReturn q ds := by
  have h0 : UnitDiagonal.FirstReturn (0,0) ds := by
    unfold UnitDiagonal.FirstReturn
    exact of_decide_eq_true hc
  obtain ⟨ha, hb⟩ := (UnitDiagonal.firstReturn_iff _ _).mp h0
  have heq (xs : List Direction) : UnitDiagonal.walk q xs = q ↔
      UnitDiagonal.walk (0,0) xs = (0,0) := by
    have hs := walk_shift q (0,0) xs
    simp only [Int.add_zero] at hs
    rw [hs]
    simp only [Prod.ext_iff]
    omega
  rw [UnitDiagonal.firstReturn_iff]
  exact ⟨(heq ds).mpr ha, fun r hr hlt he => hb r hr hlt ((heq _).mp he)⟩

/-- The endpoint reads of a physical first return in the cyclic orbit
must differ, including when this segment straddles its period boundary. -/
theorem follows_different {x : Bool} {xs : List Bool} (h : ConsistentWord P w)
    (hi : i < P) (hj : j < P) (hf : follows t P w i (x :: xs) j)
    (hc : closes (moves t (inDir w i) (x :: xs)) = true) : w i ≠ w j := by
  obtain ⟨ha, _, hd⟩ := follows_spec h hi hf
  let ds := moves t (inDir w i) (x :: xs)
  have hr := walk_firstReturn_rank rfl h.2.1 hi ds (by simp [ds, moves]) hd (closes_spec hc)
  change Drift.stableRank P w ((i + ds.length)%P) = _ at hr
  rw [ha] at hr
  rw [Drift.consistentWord_stableRank_color h hi, Drift.consistentWord_stableRank_color h hj, hr]
  intro eq
  have he := Bool.eq_iff_iff.mp eq
  simp only [decide_eq_true_eq] at he
  omega

end LangtonsAnt.S120.Motif
