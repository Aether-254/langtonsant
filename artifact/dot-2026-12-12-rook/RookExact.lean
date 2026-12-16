import RookPair
import TimeReversal

/-!
# Exact first-exit boundary data without a freshness assumption

Any state facing east with the adjacent pair from RookPair occurs
at a first east exit three steps after a suitable start. Every
other board bit can therefore be prescribed arbitrarily, even
requiring the starting board to be finite when the given one is.
The initial pose is not fixed. This converse does not assume that
the previous column was *initially empty*.
-/
namespace LangtonsAnt.Pigment.Rook
open TimeReversal
set_option maxHeartbeats 800000
variable {s : State}

def undo (s : State) := reverseC (step (reverseC s))

theorem undo_step (s : State) : step (undo s)=s := by
  rw [undo,step_reverseC_step,reverseC_involutive]

theorem preserved (h : FiniteSupport s.board) : FiniteSupport (undo s).board :=
  reverseC_finiteSupport (s:=step (reverseC s))
    (finiteSupport_flip (reverseC_finiteSupport h) (reverseC s).pos)

theorem undo_pos (s : State) : (undo s).pos=move s.pos (oppositeC s.dir) := by
  rw [undo,step_reverseC]
  rfl

theorem undo_dir (s : State) : (undo s).dir=turn (s.board (undo s).pos) s.dir := by
  rw [undo_pos,undo,step_reverseC]
  change oppositeC (turn _ (oppositeC s.dir))=_
  cases c : s.board (move s.pos (oppositeC s.dir)) <;> cases s.dir <;> rfl

theorem undo_read {p : Point} (e : p≠(undo s).pos) :
    (undo s).board p=s.board p := by
  rw [undo_pos] at e
  rw [undo,step_reverseC]
  exact flip_other _ e

theorem recover (h : s.dir=.east) (a : Pair s) :
    (undo s).pos.1=s.pos.1-1 ∧ (undo (undo s)).pos.1=s.pos.1-1 ∧
      (undo (undo s)).dir=.east := by
  have m : (undo s).pos=rear s.pos 0 := by rw [undo_pos,h];simp [rear,move,oppositeC]
  refine ⟨by rw [m];rfl,?_⟩
  have d := undo_dir s
  rw [m,h] at d
  rcases a with ⟨w,b⟩|⟨w,b⟩
  · rw [b] at d
    change (undo s).dir=.north at d
    have j : (undo (undo s)).pos=rear s.pos (-1) := by
      rw [undo_pos,d,m]
      apply Prod.ext <;> simp only [rear,move,oppositeC] <;> omega
    have u : rear s.pos (-1)≠(undo s).pos := by
      rw [m]
      simp only [rear,ne_eq,Prod.mk.injEq]
      omega
    rw [undo_dir,j,undo_read u,w,d]
    exact ⟨rfl,rfl⟩
  rw [w] at d
  change (undo s).dir=.south at d
  have j : (undo (undo s)).pos=rear s.pos 1 := by
    rw [undo_pos,d,m]
    apply Prod.ext <;> simp only [rear,move,oppositeC] <;> omega
  have u : rear s.pos 1≠(undo s).pos := by
    rw [m]
    simp only [rear,ne_eq,Prod.mk.injEq]
    omega
  rw [undo_dir,j,undo_read u,b,d]
  exact ⟨rfl,rfl⟩

def threeBack (s : State) := undo (undo (undo s))

theorem three (h : s.dir=.east) (a : Pair s) :
    (threeBack s).pos.1=s.pos.1-2 ∧ run (threeBack s) 3=s ∧
      ∀ j<3, (run (threeBack s) j).pos.1<s.pos.1 := by
  obtain ⟨i,j,d⟩ := recover h a
  have u : (threeBack s).pos.1=s.pos.1-2 := by
    rw [threeBack,undo_pos,d]
    simp only [move,oppositeC]
    omega
  refine ⟨u,?_,?_⟩
  · simp only [threeBack,run_succ,run_zero,undo_step]
  intro k e
  have l : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases l with rfl|rfl|rfl
  · rw [run_zero,u];omega
  · simp only [threeBack,run_succ,run_zero,undo_step,j];omega
  simp only [threeBack,run_succ,run_zero,undo_step,i];omega

theorem exact_exit :
    (s.dir=.east ∧ Pair s) ↔ ∃ u t, u.pos.1≤s.pos.1-2 ∧ run u t=s ∧
      ∀ j<t, (run u j).pos.1<s.pos.1 := by
  constructor
  · rintro ⟨d,b⟩
    obtain ⟨p,m,e⟩ := three d b
    exact ⟨_,3,Int.le_of_eq p,m,e⟩
  rintro ⟨u,t,p,m,e⟩
  have v := forced p (by rw [m]) e
  rwa [m] at v

theorem finite_start (f : FiniteSupport s.board) :
    FiniteSupport (threeBack s).board := preserved (preserved (preserved f))

#print axioms undo_step
#print axioms recover
#print axioms three
#print axioms exact_exit
#print axioms finite_start
end LangtonsAnt.Pigment.Rook
