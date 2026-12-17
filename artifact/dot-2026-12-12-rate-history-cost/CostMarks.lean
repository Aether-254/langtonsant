import WheelLanguage

/-!
# Mark counts in a matched periodic target
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost

open Wheel

def marks (w : Nat → Bool) (n : Nat) : Nat := ((List.range n).filter w).length

def tally (s : State) (p : Box) (T n : Nat) : Nat :=
  marks (fun i => bit s p (T+i)) n

def mass (v : Point) : Nat := v.1.natAbs+v.2.natAbs

variable {s : State} {p z : Box} {w : Nat → Bool} {v : Point} {T n P : Nat}

theorem marks_le (w : Nat → Bool) (n : Nat) : marks w n≤n := by
  have h := List.length_filter_le w (List.range n)
  rwa [List.length_range] at h

theorem marks_add (w : Nat → Bool) (n m : Nat) :
    marks w (n+m)=marks w n+marks (fun i => w (n+i)) m := by
  unfold marks
  rw [List.range_add,List.filter_append,List.length_append,List.filter_map,List.length_map]
  rfl

theorem marks_mul (h : Cycle w P) (k : Nat) : marks w (P*k)=k*marks w P := by
  induction k with
  | zero => simp [marks]
  | succ k ih =>
    rw [Nat.mul_succ,marks_add,ih,show (fun i => w (P*k+i))=w from
      funext (fun i => h.lift i k),Nat.succ_mul]

theorem tally_events (s : State) (p : Box) (T n : Nat) :
    tally s p T n=(events s p.a p.b p.c p.d T n).length := rfl

theorem tally_add (s : State) (p : Box) (T n m : Nat) :
    tally s p T (n+m)=tally s p T n+tally s p (T+n) m := by
  unfold tally
  rw [marks_add]
  simp only [Nat.add_assoc]

theorem tally_reads (h : Reads s p T w n) : tally s p T n=marks w n := by
  exact congrArg List.length (List.filter_congr (fun i hi => h i (List.mem_range.mp hi)))

theorem matched (hh : HighwayFrom s T P v) (hp : 0<P)
    (hw : Member s w) {t k : Nat} (h : Reads s p t w (P*k)) :
    tally s p t (P*k)=k*marks w P := by
  rw [tally_reads h,marks_mul (physical_period hh hp hw)]

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.marks_le
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.marks_add
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.marks_mul
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.tally_events
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.tally_add
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.tally_reads
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.matched
