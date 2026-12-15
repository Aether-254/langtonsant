import RibbonHamming

/-!
# Compatibility of a candidate continuation with a known trace

If any read contradicts the accumulated memory, the proposed future
word cannot occur. Initially unknown cells are learned on first read.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Probe
open Entry

def continuity (t : Trace) : List Bool → Bool
  | [] => true
  | c::l => (options t.u t.p).contains c && continuity (t.next c) l

variable {t : Trace} {s : State} 

theorem reads_compatible (h : t.Holds s) (n : Nat) :
    continuity t (reads s n)=true := by
  induction n generalizing t s with
  | zero => rfl
  | succ n ih =>
    rw [reads_cons,continuity,Bool.and_eq_true,List.contains_iff_mem]
    exact ⟨h.1.symm ▸ h.2.2 s.pos,ih h.next⟩

def quick := Entry.letters "RRRRLR"
def low := Entry.letters "RRLRLLRLRRRRLR"

end LangtonsAnt.FinitePassage.Span.Ribbon.Probe

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.reads_compatible
