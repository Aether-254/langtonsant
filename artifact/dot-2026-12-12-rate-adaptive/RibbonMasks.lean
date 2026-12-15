import RibbonWord

/-!
# A family of disjoint rivals for the abstract decoder

A mask toggles just the indicated marks of a single finite 464-tick
target. All other ticks, including every tick after 463, agree. The
lists are deliberately explicit; only the checked properties matter.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Probe

def target : List Nat := [0,14,47,57,104,118,151,161,208,222,255,265,312,326,359,369,416,430,463]

def toggle (mask : List Nat) :=
  target.filter (fun i => !mask.contains i) ++ mask.filter (fun i => !target.contains i)

def batch00 : List (List Nat) :=
  [[0],[14],[47],[57],[104],[118],[151],[161]]

def batch01 : List (List Nat) :=
  [[208],[222],[255],[265],[312],[326],[359],[369]]

def batch02 : List (List Nat) :=
  [[416],[430],[463],[1],[5],[9],[13],[17]]

def batch03 : List (List Nat) :=
  [[21],[25],[29],[33],[37],[41],[440],[460]]

def batch04 : List (List Nat) :=
  [[24,78],[44,58],[48,54],[52,66],[56,62],[60,70],[64,82],[68,74]]

def batch05 : List (List Nat) :=
  [[67,97],[87,101],[91,125],[95,105],[99,113],[103,109],[107,117],[111,133]]

def batch06 : List (List Nat) :=
  [[115,121],[119,137],[123,141],[127,145],[128,182],[148,162],[152,158],[156,170]]

def batch07 : List (List Nat) :=
  [[160,166],[164,174],[168,186],[172,178],[171,201],[191,205],[195,229],[199,209]]

def batch08 : List (List Nat) :=
  [[203,217],[207,213],[211,221],[215,237],[219,225],[223,241],[227,245],[231,249]]

def batch09 : List (List Nat) :=
  [[232,286],[252,266],[256,262],[260,274],[264,270],[268,278],[272,290],[276,282]]

def batch10 : List (List Nat) :=
  [[275,305],[295,309],[299,333],[303,313],[307,321],[311,317],[315,325],[319,341]]

def batch11 : List (List Nat) :=
  [[323,329],[327,345],[331,349],[335,353],[336,390],[356,370],[360,366],[364,378]]

def batch12 : List (List Nat) :=
  [[368,374],[372,382],[376,394],[380,386],[379,409],[399,413],[403,437],[407,417]]

def batch13 : List (List Nat) :=
  [[411,425],[415,421],[419,429],[423,445],[427,433],[431,449],[435,453],[439,457]]

def masks : List (List Nat) :=
  batch00 ++
  batch01 ++
  batch02 ++
  batch03 ++
  batch04 ++
  batch05 ++
  batch06 ++
  batch07 ++
  batch08 ++
  batch09 ++
  batch10 ++
  batch11 ++
  batch12 ++
  batch13

def ok (mask : List Nat) : Bool :=
  mask.any (fun i => decide (i<464)) && valid ((toggle mask).filter (fun x => x%2==0)) &&
    valid ((toggle mask).filter (fun x => x%2==1))

set_option maxRecDepth 8192

theorem target_eq : target=(List.range 464).filter pulse := by decide +kernel

theorem target_valid : valid target=true := by decide +kernel

theorem matched : masks.length=112 := by decide +kernel

private def fresh (t : Nat) : List Nat → Bool
  | [] => true
  | i::xs => !t.testBit i && fresh (t ||| (1 <<< i)) xs

private theorem distinct {t : Nat} {xs : List Nat} (h : fresh t xs=true) :
    xs.Nodup ∧ ∀ i∈xs, t.testBit i=false := by
  induction xs generalizing t with
  | nil => simp
  | cons i xs ih =>
    rw [fresh,Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨hd,hm⟩ := ih h.2
    simp only [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_false_iff,
      decide_eq_false_iff_not] at hm
    refine ⟨List.nodup_cons.mpr ⟨fun hi => (hm i hi).2 rfl,hd⟩,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact h.1
    exact (hm j hj).1

theorem apart : masks.flatten.Nodup := (distinct (t:=0) (by decide +kernel)).1

end LangtonsAnt.FinitePassage.Span.Ribbon.Probe

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.target_eq
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.target_valid
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.matched
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.apart
