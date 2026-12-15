import LedgerModel
import LedgerActive

/-!
# One fixed predictor for all initial black counts

Given only the past read colors, reconstruct the least initial ink in
a north-facing frame and make the next query there. This predicts a
white first visit and otherwise alternates the known color. It errs
exactly at first visits to initially black sites, on arbitrary boards.
-/
namespace LangtonsAnt.Pigment.Scribe
open Ledger Fuse
set_option maxHeartbeats 0
variable {s t : State} {n : Nat}

def guess (xs : List Bool) := readColor (model xs).toState xs.length

def Hit (s : State) (n : Nat) := First s n ∧ s.board (run s n).pos=true

theorem first_iff : First s n ↔ ¬Query s n (run s n).pos := by
  constructor
  · rintro a ⟨k,l,e⟩
    exact a k l e
  exact fun a k l e => a ⟨k,l,e⟩

theorem framed_error (x : s.pos=(0,0)) (a : s.dir=.north) :
    guess (tape s n)≠readColor s n ↔ Hit s n := by
  let m := (model (tape s n)).toState
  have y : m.pos=s.pos := x.symm
  have b : m.dir=s.dir := a.symm
  have memo (p : Point) : m.board p=true ↔ Query s n p ∧ s.board p=true := by
    change decide (p∈collect (0,0) .north (tape s n))=true ↔ _
    rw [decide_eq_true_eq,←x,←a,collected]
  have w : Same m s n := by
    apply (cylinder y b).mpr
    intro k l
    exact Bool.eq_iff_iff.mpr ((memo _).trans (and_iff_right ⟨k,l,rfl⟩))
  obtain ⟨e,_,c⟩ := route y b w
  unfold guess
  rw [show (tape s n).length=n by simp [tape]]
  change (run m n).board (run m n).pos ≠ (run s n).board (run s n).pos ↔ Hit s n
  rw [e,ne_eq,c,Bool.eq_iff_iff,memo,Hit,first_iff]
  constructor
  · intro h
    by_cases q : s.board (run s n).pos=true
    · exact ⟨fun j => h (and_iff_right j),q⟩
    exact (h ⟨fun m => m.2,fun g => (q g).elim⟩).elim
  rintro ⟨k,l⟩ h
  exact k (h.mpr l).1

theorem transformed (r : Direction) (v : Point) :
    Hit (translate v (rotateState r s)) n ↔ Hit s n := by
  have same (k : Nat) : (run (translate v (rotateState r s)) k).pos=
      addPoint v (rotatePoint r (run s k).pos) := by
    rw [translate_run,rotate_run];rfl
  have distinct (u p : Point) :
      addPoint v (rotatePoint r u)=addPoint v (rotatePoint r p) ↔ u=p := by
    constructor
    · intro h
      simp only [addPoint,Prod.mk.injEq] at h
      have e : rotatePoint r u=rotatePoint r p := by apply Prod.ext <;> omega
      simpa using congrArg (rotatePoint (inverseRotation r)) e
    exact fun h => h ▸ rfl
  have first : First (translate v (rotateState r s)) n ↔ First s n := by
    simp only [First,same,ne_eq,distinct]
  have bits (t : State) : Hit t n ↔ First t n ∧ readColor t n=true := by
    unfold Hit
    exact and_congr_right fun z => by rw [z.untoggled]
  rw [bits,bits,first,translate_readColor,rotate_readColor]

theorem error (s : State) (n : Nat) :
    guess (tape s n)≠readColor s n ↔ Hit s n := by
  obtain ⟨r,v,x,d⟩ := align s blank
  have h := framed_error (n:=n) x d
  have e : tape (translate v (rotateState r s)) n=tape s n := by
    apply tape_eq.mpr
    intro k _
    rw [translate_readColor,rotate_readColor]
  rw [e,translate_readColor,rotate_readColor,transformed] at h
  exact h

#print axioms framed_error
#print axioms transformed
#print axioms error
end LangtonsAnt.Pigment.Scribe
