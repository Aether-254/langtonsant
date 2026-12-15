import EntryReverse

/-!
# A reverse obstruction from the first three predecessor cells

The 14-step candidate RRLRRLRRLRRLLR is a possible first-entry
experiment, but its first reads would place the ant on x=0 three
ticks before a claimed new x=0 record.
-/
namespace LangtonsAnt.FinitePassage.Span.Entry

def excluded := letters "RRLRRLRRLRRLLR"
def rival := letters "RRLLRRRRLLRRLR"

def Preceded (s : State) (n : Nat) : Prop :=
  (n=10 → reads (run s 2) 3=letters "RLR") ∧
  (n=14 →
    (reads s 5=letters "LRLLR" ∧ reads (run s 5) n=usualFourteen) ∨
    (readColor s 4=true ∧ reads (run s 5) n=rival))

variable {s : State} {n : Nat}

theorem Gap.excluded_impossible (h : Gap (run s 5) 14) (hp : (run s 2).pos.1<0) :
    reads (run s 5) 14 ≠ excluded := by
  intro he
  have hh := Trace.known_start h
  rw [he,show 5=3+2 from rfl,run_add] at hh
  have hr := (Trace.Known.backtrack (s:=run s 3) (l:=letters "RR") hh (by decide +kernel)).2
  have hx := from_step (run s 2)
  change fromPoint (run s 3).pos (run s 3).dir=(run s 2).pos at hx
  rw [←hr.1,←hr.2.1] at hx
  have hz : (run s 2).pos.1=0 := by rw [←hx];decide +kernel
  omega

theorem Gap.preceded (h : Gap (run s 5) n) (hp : (run s 2).pos.1<0)
    (hm : (reads (run s 5) n,(run (run s 5) n).pos.2)∈allowed n) : Preceded s n := by
  have hh := Trace.known_start h
  constructor
  · rintro rfl
    rw [h.ten.1,show 5=2+3 from rfl,run_add] at hh
    have he := (Trace.Known.backtrack (s:=run s 2) (l:=letters "RLR") hh (by decide +kernel)).1
    exact he
  rintro rfl
  change (reads (run s 5) 14,(run (run s 5) 14).pos.2)∈permitted at hm
  simp only [permitted,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
  rcases hm with ⟨ha,_⟩|⟨ha,_⟩|⟨ha,_⟩
  · rw [ha] at hh
    have he := (Trace.Known.backtrack (s:=s) (l:=letters "RLLRL") hh (by decide +kernel)).1
    exact .inl ⟨he,ha⟩
  · exact False.elim (h.excluded_impossible hp ha)
  rw [ha,show 5=4+1 from rfl,run_add] at hh
  have he := (Trace.Known.backtrack (s:=run s 4) (l:=letters "L") hh (by decide +kernel)).1
  change [readColor s 4]=[true] at he
  exact .inr ⟨(List.cons.inj he).1,ha⟩

theorem reads_translate (s : State) (v : Point) (n : Nat) :
    reads (translate v s) n=reads s n := by
  rw [reads,reads]
  exact List.map_congr_left (fun _ _ => translate_readColor _ _ _)

theorem reads_rotate (s : State) (r : Direction) (n : Nat) :
    reads (rotateState r s) n=reads s n :=
  congrArg Prod.fst (arrival_rotate s r n)

theorem Preceded.translate_iff (v : Point) (s : State) (n : Nat) :
    Preceded (translate v s) n ↔ Preceded s n := by
  simp only [Preceded,translate_run,reads_translate,translate_readColor]

theorem Preceded.rotate_iff (r : Direction) (s : State) (n : Nat) :
    Preceded (rotateState r s) n ↔ Preceded s n := by
  simp only [Preceded,rotate_run,reads_rotate,rotate_readColor]

end LangtonsAnt.FinitePassage.Span.Entry

#print axioms LangtonsAnt.FinitePassage.Span.Entry.Gap.excluded_impossible
#print axioms LangtonsAnt.FinitePassage.Span.Entry.Gap.preceded
#print axioms LangtonsAnt.FinitePassage.Span.Entry.Preceded.rotate_iff
