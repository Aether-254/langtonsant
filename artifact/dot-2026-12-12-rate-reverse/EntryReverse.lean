import EntryTwentyFour

/-!
# Reverse read implications of a known finite word

A forward word fixes the initial colors at the first visits to
its sites. Reverse steps that stay in this known memory therefore
need no assumptions on the rest of the initial board.
-/
namespace LangtonsAnt.FinitePassage.Span.Entry

def constrains (u : Memory) (s : State) : Prop :=
  ∀ q c, u.lookup q=some c → s.board q=c

def initial (p : Point) (d : Direction) : List Bool → Memory
  | [] => []
  | c::cs => (p,c)::initial (move p (turn c d)) (turn c d) cs

theorem initial_sound (s : State) (n : Nat) :
    constrains (initial s.pos s.dir (reads s n)) s := by
  induction n generalizing s with
  | zero => intro q c h; contradiction
  | succ n ih =>
    intro q c h
    rw [reads_cons,initial,List.lookup_cons] at h
    by_cases he : q=s.pos
    · subst q;simp at h;exact h
    rw [beq_eq_false_iff_ne.mpr he] at h
    have hh := ih (step s) q c h
    change flip s.board s.pos q=c at hh
    rwa [flip_other _ he] at hh

def opposite : Direction → Direction
  | .east => .west
  | .south => .north
  | .west => .east
  | .north => .south

def fromPoint (p : Point) (d : Direction) : Point := move p (opposite d)

theorem from_move (p : Point) (d : Direction) : fromPoint (move p d) d=p := by
  cases d <;> simp [fromPoint,move,opposite]

theorem from_step (s : State) : fromPoint (step s).pos (step s).dir=s.pos := from_move _ _

namespace Trace

def Known (t : Trace) (s : State) : Prop :=
  t.p=s.pos ∧ t.d=s.dir ∧ constrains t.u s

def retreat (t : Trace) (c : Bool) : Trace :=
  let q := fromPoint t.p t.d
  ⟨q,turn (!c) t.d,(q,c)::t.u⟩

def prior (t : Trace) (l : List Bool) := l.foldl retreat t

def matchesPast (t : Trace) : List Bool → Bool
  | [] => true
  | c::cs => t.u.lookup (fromPoint t.p t.d) == some (!c) && (t.retreat c).matchesPast cs

variable {s : State} {t : Trace} {c : Bool}

theorem Known.retreat (h : Known t (step s))
    (hc : t.u.lookup (fromPoint t.p t.d)=some (!c)) :
    s.board s.pos=c ∧ Known (t.retreat c) s := by
  obtain ⟨hp,hd,hu⟩ := h
  have hq : fromPoint t.p t.d=s.pos := by rw [hp,hd,from_step]
  rw [hq] at hc
  have hh := hu _ _ hc
  change flip s.board s.pos s.pos= !c at hh
  rw [flip_same] at hh
  have he : s.board s.pos=c := by simpa using congrArg Bool.not hh
  subst c
  unfold Trace.retreat Known
  rw [hq,hd]
  refine ⟨rfl,rfl,?_,?_⟩
  · change turn (!(s.board s.pos)) (turn (s.board s.pos) s.dir)=s.dir
    cases s.board s.pos <;> cases s.dir <;> rfl
  intro q b hb
  by_cases he : q=s.pos
  · subst q;simpa using hb
  change ((s.pos,s.board s.pos)::t.u).lookup q=some b at hb
  rw [List.lookup_cons,beq_eq_false_iff_ne.mpr he] at hb
  have hg := hu q b hb
  change flip s.board s.pos q=b at hg
  rwa [flip_other _ he] at hg

theorem Known.backtrack {l : List Bool}
    (h : Known t (run s l.length)) (hf : t.matchesPast l=true) :
    reads s l.length=l.reverse ∧ Known (t.prior l) s := by
  induction l generalizing t with
  | nil => exact ⟨rfl,h⟩
  | cons c l ih =>
    rw [matchesPast,Bool.and_eq_true,beq_iff_eq] at hf
    rw [List.length_cons,run_succ] at h
    obtain ⟨hc,hk⟩ := h.retreat hf.1
    obtain ⟨hr,hp⟩ := ih hk hf.2
    refine ⟨?_,hp⟩
    rw [List.length_cons,reads_append,hr,List.reverse_cons]
    change _++[(run s l.length).board (run s l.length).pos]=_
    rw [hc]

def source (w : List Bool) : Trace := ⟨(0,0),.east,initial (0,0) .east w⟩

theorem known_start {n : Nat} (h : Gap s n) : Known (source (reads s n)) s := by
  refine ⟨h.start.symm,h.east.symm,?_⟩
  have h' := initial_sound s n
  rw [h.start,h.east] at h'
  exact h'

end Trace

end LangtonsAnt.FinitePassage.Span.Entry

#print axioms LangtonsAnt.FinitePassage.Span.Entry.initial_sound
#print axioms LangtonsAnt.FinitePassage.Span.Entry.Trace.Known.backtrack
#print axioms LangtonsAnt.FinitePassage.Span.Entry.Trace.known_start
