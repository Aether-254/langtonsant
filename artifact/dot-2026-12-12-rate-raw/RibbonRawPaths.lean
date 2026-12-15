import RibbonRawMasks

/-!
# Both short alternatives force a first outward step

All headings here are in the normalized east-facing chart. The 10-step
word crosses east at x=1. The 35-step word crosses north at y=6.
The certificate checks all earlier prefixes, not just the final pose.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw

def escapes (q : Direction) (L : Int) (u : Entry.Trace) : List Bool → Bool
  | [] => decide (L < along q u.p)
  | c::cs => decide (along q u.p ≤ L) && escapes q L (u.next c) cs

def Hits (s : State) (q : Direction) (L : Int) (n : Nat) : Prop :=
  (∀ i<n, along q (run s i).pos ≤ L) ∧ L < along q (run s n).pos

variable {s : State} {q : Direction} {L : Int} {u : Entry.Trace} {w : List Bool}

theorem hits (h : u.Holds s) (hf : u.fixes w=true) (he : escapes q L u w=true) :
    Hits s q L w.length := by
  induction w generalizing s u with
  | nil =>
    rw [escapes,decide_eq_true_eq,h.1] at he
    exact ⟨fun i hi => by simp at hi,he⟩
  | cons c cs ih =>
    rw [Entry.Trace.fixes,Bool.and_eq_true,beq_iff_eq] at hf
    rw [escapes,Bool.and_eq_true,decide_eq_true_eq,h.1] at he
    have hb := h.2.2 s.pos
    rw [←h.1,hf.1,List.mem_singleton,h.1] at hb
    subst c
    obtain ⟨ha,hz⟩ := ih h.next hf.2 he.2
    constructor
    · intro i hi
      cases i with
      | zero => exact he.1
      | succ i =>
        rw [List.length_cons] at hi
        rw [Nat.add_comm i 1,run_add]
        exact ha i (by omega)
    rw [List.length_cons,Nat.add_comm _ 1,run_add]
    exact hz

def ten := Entry.letters "RRRLLLLRLR"
def thirtyFive := Entry.letters "RRRLRRRRLLLLRLRLRRLRRRRLLLLRLRRRRLR"

theorem east_path :
    (frame cells10).fixes ten=true ∧ escapes .east 0 (frame cells10) ten=true ∧
      ten.length=10 := by decide +kernel

set_option maxRecDepth 4096 in
theorem north_path :
    (frame cells35).fixes thirtyFive=true ∧ escapes .north 5 (frame cells35) thirtyFive=true ∧
      thirtyFive.length=35 := by decide +kernel

theorem east (h : (frame cells10).Holds s) : Hits s .east 0 10 := by
  rw [←east_path.2.2]
  exact hits h east_path.1 east_path.2.1

theorem north (h : (frame cells35).Holds s) : Hits s .north 5 35 := by
  rw [←north_path.2.2]
  exact hits h north_path.1 north_path.2.1

theorem view_step (s : State) (d : Direction) (i : Nat) :
    along (rotateDir (eastward s.dir) d) (run (view s) i).pos =
      along d (run s i).pos - along d s.pos := by
  rw [view,rotate_run]
  simp only [rotateState,along_rotate,Entry.center_pos]
  cases d <;> simp only [along] <;> omega

theorem Hits.physical {a b c d : Int} {t n : Nat} {r : Direction}
    (h : Hits (view (run s t)) q L (n+1)) (hq : rotateDir (eastward (run s t).dir) r=q)
    (hl : front s a b c d r t=along r (run s t).pos+L) :
    record s a b c d (t+n)=true := by
  subst q
  apply over (q:=r)
  · intro j hj
    have hh := h.1 (j+1) (by omega)
    rw [view_step,←run_add,←Nat.add_assoc] at hh;omega
  have hh := h.2
  rw [view_step,←run_add,←Nat.add_assoc] at hh;omega

end LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.hits
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.east_path
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.north_path
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.east
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.north
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.view_step
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.Hits.physical
