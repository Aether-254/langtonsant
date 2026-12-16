import SignTraceSignature
import BlankClock

/-!
# Unused initial ink and the full blank read tape

Physical starting poses are normalized by rotation and translation.
Ink which is never queried need not be absent from the initial board.
-/

namespace LangtonsAnt.SignTrace.Dormant

def Untouched (s : State) := ∀ i, s.board (run s i).pos=false

def clean (s : State) := translate s.pos (rotateState s.dir blank)

variable {s t : State} {n : Nat}

theorem prefix_link (hp : s.pos=t.pos) (hd : s.dir=t.dir)
    (hr : ∀ i, i<n → readColor s i=readColor t i) :
    (run s n).pos=(run t n).pos ∧ (run s n).dir=(run t n).dir ∧
      ∀ q, ((run s n).board q=(run t n).board q ↔ s.board q=t.board q) := by
  induction n with
  | zero => exact ⟨hp,hd,fun _ => Iff.rfl⟩
  | succ n ih =>
    obtain ⟨hp',hd',hb⟩ := ih (fun i hi => hr i (by omega))
    have hc := hr n (by omega)
    unfold readColor at hc
    refine ⟨?_,?_,?_⟩
    · change move (run s n).pos (turn _ (run s n).dir)=_
      rw [hc,hp',hd']
      rfl
    · change turn _ (run s n).dir=_
      rw [hc,hd']
      rfl
    intro q
    change flip (run s n).board (run s n).pos q=flip (run t n).board (run t n).pos q ↔ _
    rw [hp',←hb]
    by_cases he : q=(run t n).pos
    · rw [he,flip_same,flip_same]
      simp
    rw [flip_other _ he,flip_other _ he]

theorem query_iff (hp : s.pos=t.pos) (hd : s.dir=t.dir) :
    readColor s=readColor t ↔ ∀ i, s.board (run s i).pos=t.board (run s i).pos := by
  constructor
  · intro he i
    obtain ⟨hpos,_,hb⟩ := prefix_link (n:=i) hp hd (fun j _ => congrFun he j)
    apply (hb _).mp
    have hc := congrFun he i
    rw [readColor,readColor,←hpos] at hc
    exact hc
  intro hh
  funext i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    obtain ⟨hpos,_,hb⟩ := prefix_link hp hd ih
    rw [readColor,readColor,←hpos]
    exact (hb _).mpr (hh i)

theorem matched (s : State) : s.pos=(clean s).pos ∧ s.dir=(clean s).dir := by
  cases he : s.dir <;> simp [clean,blank,translate,rotateState,rotatePoint,rotateDir,he,
    Direction.right,Direction.left]

theorem tape (s : State) : readColor (clean s)=readColor blank := by
  funext i
  rw [clean,translate_readColor,rotate_readColor]

theorem blank_iff (s : State) : Untouched s ↔ readColor s=readColor blank := by
  rw [←tape s,query_iff (matched s).1 (matched s).2]
  exact Iff.rfl

end LangtonsAnt.SignTrace.Dormant
