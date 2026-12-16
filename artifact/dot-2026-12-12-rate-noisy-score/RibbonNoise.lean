import RibbonPeriodRead

/-!
# Tolerance for externally erased and flipped observations.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore

/-- A missing bit contributes no mismatch; erasures are counted separately. -/
def loss (w : Nat → Option Bool) (f : Nat → Bool) (n : Nat) :=
  ((List.range n).filter fun i => match w i with
    | none => false
    | some b => b != f i).length

def holes (w : Nat → Option Bool) (n : Nat) :=
  ((List.range n).filter fun i => (w i).isNone).length

def observed (s : State) (a b c d : Int) (t : Nat) (i : Nat) :=
  record s a b c d (t+i)

def model (p i : Nat) := pulse (p+i)

def vote (w : Nat → Option Bool) (P e p : Nat) :=
  decide (104∣P) && decide (loss w (model p) P≤e)

/-- The first P argument values of w are the samples. An adversary may
erase any sites and invert some remaining bits, within the stated bound. -/
def decode (w : Nat → Option Bool) (P e : Nat) : Option Nat :=
  (List.range 104).find? (vote w P e)

variable {s : State} {a b c d : Int} {U P t p e : Nat} {w : Nat → Option Bool}

theorem triangle (s : State) (a b c d : Int) (t p n : Nat) (w : Nat → Option Bool) :
    errors s a b c d t p n ≤ loss w (observed s a b c d t) n+loss w (model p) n+holes w n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    unfold errors loss holes observed model at ih ⊢
    rw [List.range_succ]
    simp only [List.filter_append,List.length_append]
    cases hw : w n
    · cases hr : record s a b c d (t+n) <;> cases hm : pulse (p+n) <;>
        simp only [List.filter_cons,hw,hr,hm] <;> simp <;> omega
    · rename_i b'
      cases b' <;> cases hr : record s a b c d (t+n) <;> cases hm : pulse (p+n) <;>
        simp only [List.filter_cons,hw,hr,hm] <;> simp <;> omega

theorem same_loss (h : errors s a b c d t p P=0) (w : Nat → Option Bool) :
    loss w (observed s a b c d t) P=loss w (model p) P := by
  unfold loss
  congr 1
  apply List.filter_congr
  intro i hi
  have hh : observed s a b c d t i=model p i := by
    rw [Bool.eq_iff_iff,observed,model,pulse,decide_eq_true_eq]
    exact (zero_errors.mp h) i (List.mem_range.mp hi)
  rw [hh]

/-- Besides covering two-sided noise, the parity bound discounts one
erasure when the number of erasures is odd. -/
theorem vote_iff (proof : Plans) (hs : InkRectangle s a b c d)
    (hc : SignalCycle s a b c d U P) (hp : 0<P) (ht : U≤t)
    (hw : loss w (observed s a b c d t) P≤e)
    (hb : 520*(e+holes w P/2)<P) :
    vote w P e p=true ↔ 104∣P ∧ errors s a b c d t p P=0 := by
  rw [vote,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨hd,he⟩
    refine ⟨hd,?_⟩
    rcases dichotomy proof hs hc hp hd ht p with hx|⟨k,_,hx,hk⟩
    · exact hx
    have := triangle s a b c d t p P w
    omega
  rintro ⟨hd,he⟩
  exact ⟨hd,by rw [←same_loss he];exact hw⟩

end LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore.triangle
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore.vote_iff
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore.same_loss
