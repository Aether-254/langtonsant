import PassageRecords

/-!
# A unit discrepancy consumes exactly one unit of front separation
-/
namespace LangtonsAnt.FinitePassage.Span.History

def charge (x y : Bool) : Nat := if x=y then 0 else 1

def apart (a b c d : Int) := (a-c).natAbs+(b-d).natAbs

variable {a b c d x y : Int}

theorem high (h : y≤b+1) (g : y≤d+1) :
    (b-d).natAbs = (max b y-max d y).natAbs+charge (decide (b<y)) (decide (d<y)) := by
  by_cases hb : b<y <;> by_cases hd : d<y <;>
    simp [charge,hb,hd] <;> omega

theorem low (h : a-1≤y) (g : c-1≤y) :
    (a-c).natAbs = (min a y-min c y).natAbs+charge (decide (y<a)) (decide (y<c)) := by
  by_cases ha : y<a <;> by_cases hc : y<c <;>
    simp [charge,ha,hc] <;> omega

/-- Both old intervals contain x, the current head projection. Thus an
    arrival y can expand only the same extreme in both observations. -/
theorem step (f : a≤x ∧ x≤b) (g : c≤x ∧ x≤d) (h : x-1≤y ∧ y≤x+1) :
    apart a b c d =
      apart (min a y) (max b y) (min c y) (max d y) +
      charge (decide (y<a ∨ b<y)) (decide (y<c ∨ d<y)) := by
  unfold apart
  by_cases he : y≤x
  · have hb : ¬b<y := by omega
    have hd : ¬d<y := by omega
    simp only [show max b y=b by omega,show max d y=d by omega,hb,hd,or_false]
    have hh := low (a:=a) (c:=c) (y:=y) (by omega) (by omega)
    omega
  have ha : ¬y<a := by omega
  have hc : ¬y<c := by omega
  simp only [show min a y=a by omega,show min c y=c by omega,ha,hc,false_or]
  have hh := high (b:=b) (d:=d) (y:=y) (by omega) (by omega)
  omega

end LangtonsAnt.FinitePassage.Span.History

#print axioms LangtonsAnt.FinitePassage.Span.History.high
#print axioms LangtonsAnt.FinitePassage.Span.History.low
#print axioms LangtonsAnt.FinitePassage.Span.History.step
