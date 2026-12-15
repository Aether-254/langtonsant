import EntryPulses

/-!
# A forced continuation and the spurious low landing

The 14-step branch landing three rows to the right of the entry
heading forces a further record within ten ticks. It cannot occur
when the next ten ticks are record-free on that axis. All remaining
branches, as well as the 10-step branch, force the same four reads.
-/
namespace LangtonsAnt.FinitePassage.Span.Entry

structure Trace where
  p : Point
  d : Direction
  u : Memory

namespace Trace

def next (t : Trace) (c : Bool) : Trace :=
  ⟨move t.p (turn c t.d),turn c t.d,(t.p,!c)::t.u⟩

def walk (t : Trace) (l : List Bool) := l.foldl next t

def fixes (t : Trace) : List Bool → Bool
  | [] => true
  | c::cs => options t.u t.p == [c] && (next t c).fixes cs

def Holds (t : Trace) (s : State) := t.p=s.pos ∧ t.d=s.dir ∧ Valid t.u s

variable {t : Trace} {s : State}

theorem Holds.next (h : Holds t s) : Holds (t.next (s.board s.pos)) (step s) := by
  obtain ⟨hp,hd,hu⟩ := h
  unfold Holds Trace.next
  rw [hp,hd]
  exact ⟨rfl,rfl,hu.advance⟩

theorem Holds.walk (h : Holds t s) (n : Nat) :
    Holds (t.walk (reads s n)) (run s n) := by
  induction n generalizing s t with
  | zero => exact h
  | succ n ih =>
    rw [reads_cons,Nat.add_comm n 1,run_add]
    exact ih h.next

theorem Holds.fixed (h : Holds t s) {l : List Bool} (hf : t.fixes l=true) :
    reads s l.length=l := by
  induction l generalizing t s with
  | nil => rfl
  | cons c l ih =>
    rw [fixes,Bool.and_eq_true,beq_iff_eq] at hf
    have hh := h.2.2 s.pos
    rw [←h.1] at hh
    rw [hf.1,List.mem_singleton,h.1] at hh
    subst c
    rw [List.length_cons,reads_cons,ih h.next hf.2]

def origin : Trace := ⟨(0,0),.east,[]⟩

end Trace

def suffix := letters "RRRL"

def permitted : List (List Bool × Int) :=
  [(usualFourteen,1),(letters "RRLRRLRRLRRLLR",1),(letters "RRLLRRRRLLRRLR",1)]

private def low := letters "RRLRLLRLRRRRLR"
private def repeatLow := letters "RRRLLLLRLR"

private theorem low_path :
    (Trace.origin.walk low).fixes repeatLow=true ∧
    ((Trace.origin.walk low).walk repeatLow).p.1=2 := by decide +kernel

variable {s : State} {n : Nat}

theorem Gap.follows (h : Gap s n) :
    (Trace.origin.walk (reads s n)).Holds (run s n) :=
  Trace.Holds.walk (t:=Trace.origin) (s:=s)
    ⟨h.start.symm,h.east.symm,valid_start h.clear⟩ n

theorem Gap.upper (h : Gap s 14) (hb : (run s 24).pos.1≤1) :
    (reads s 14,(run s 14).pos.2)∈permitted := by
  have hh := h.fourteen
  simp only [alternatives,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hh
  simp only [permitted,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  rcases hh with ha|hc|⟨he,_⟩|hd
  · exact .inl ha
  · exact .inr (.inl hc)
  · have hf := h.follows
    change reads s 14=low at he
    rw [he] at hf
    have hs : reads (run s 14) 10=repeatLow := hf.fixed low_path.1
    have hx := (hf.walk 10).1
    rw [hs,←run_add] at hx
    have hl := low_path.2
    rw [hx] at hl
    change (run s 24).pos.1=2 at hl
    omega
  exact .inr (.inr hd)

theorem Gap.more_ten (h : Gap s 10) : reads (run s 10) 4=suffix := by
  have hf := h.follows
  rw [h.ten.1] at hf
  exact hf.fixed (l:=suffix) (by decide +kernel)

theorem Gap.more_fourteen (h : Gap s 14) : reads (run s 14) 4=suffix := by
  have hf := h.follows
  have hh := h.fourteen
  simp only [alternatives,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hh
  rcases hh with ⟨ha,_⟩|⟨ha,_⟩|⟨ha,_⟩|⟨ha,_⟩ <;> rw [ha] at hf <;>
    exact hf.fixed (l:=suffix) (by decide +kernel)

end LangtonsAnt.FinitePassage.Span.Entry

#print axioms LangtonsAnt.FinitePassage.Span.Entry.Trace.Holds.fixed
#print axioms LangtonsAnt.FinitePassage.Span.Entry.Gap.upper
#print axioms LangtonsAnt.FinitePassage.Span.Entry.Gap.more_ten
#print axioms LangtonsAnt.FinitePassage.Span.Entry.Gap.more_fourteen
