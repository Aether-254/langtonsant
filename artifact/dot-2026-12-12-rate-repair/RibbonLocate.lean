import RibbonRepair

/-!
# An explicit witness inside a finite comparison

A Lock includes the location of a 464-bit sample, its phase and
its width guard. Up to one discrepancy is repaired in a 611-bit
guarded panel, while a failed panel pays for 624 ticks at two
discrepancies. The 13 unused ticks keep the phase aligned.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

def Lock (s : State) (a b c d : Int) (t p n : Nat) : Prop :=
  ∃ r : Nat, r+464≤n ∧ (p+r)%104=0 ∧ Broad s a b c d (t+r) ∧ Shorter s a b c d (t+r)

variable {s : State} {a b c d : Int} {t p n m k : Nat}

theorem Lock.back (h : Lock s a b c d (t+m) (p+m) (n-m)) (hm : m≤n) :
    Lock s a b c d t p n := by
  obtain ⟨r,hr,hp,hw,hs⟩ := h
  exact ⟨m+r,by omega,by omega,by rw [←Nat.add_assoc];exact hw,
    by rw [←Nat.add_assoc];exact hs⟩

theorem errors_split (s : State) (a b c d : Int) (t p : Nat) (hm : m≤n) :
    errors s a b c d t p n=errors s a b c d t p m+
      errors s a b c d (t+m) (p+m) (n-m) := by
  have h := errors_add s a b c d t p m (n-m)
  rwa [Nat.add_sub_of_le hm] at h

theorem errors_phase (s : State) (a b c d : Int) (t n : Nat) :
    errors s a b c d t p n=errors s a b c d t (p%104) n := by
  unfold errors
  congr 1
  apply List.filter_congr
  intro i _
  have hh : pulse (p+i)=pulse (p%104+i) := by
    rw [pulse,pulse,show (p+i)%104=(p%104+i)%104 by omega]
  rw [hh]

theorem errors_growth (s : State) (a b c d : Int) (t p k : Nat) :
    let e := errors s a b c d t p (104*k)
    width s a b t+2*k≤width s a b (t+104*k)+2*e ∧
      width (rotateState .east s) c d t+2*k≤width (rotateState .east s) c d (t+104*k)+2*e := by
  induction k with
  | zero => simp
  | succ k ih =>
    dsimp only at ih ⊢
    rw [Nat.mul_succ 104 k,errors_add,←Nat.add_assoc t (104*k) 104]
    by_cases he : errors s a b c d (t+104*k) (p+104*k) 104=0
    · have := (zero_errors.mp he).first
      omega
    have := width_mono s a b (Nat.le_add_right (t+104*k) 104)
    have := width_mono (rotateState .east s) c d (Nat.le_add_right (t+104*k) 104)
    omega

theorem protect_wide (hs : InkRectangle s a b c d) (hp : p%104=14)
    (hw : WideAt s a b c d t) (hn : 312*errors s a b c d t p n+611≤n) :
    Lock s a b c d t p n := by
  induction n using Nat.strongRecOn generalizing t p with
  | ind n ih =>
    by_cases he : errors s a b c d t p 611≤1
    · have hu := hw.later (Nat.le_add_right t 90)
      rw [errors_phase,hp] at he
      refine ⟨90,by omega,by omega,?_,restore he hs hw⟩
      unfold WideAt at hu
      unfold Broad
      omega
    have hx := errors_split s a b c d t p (show 611≤n by omega)
    have hm : 624≤n := by omega
    have hy := errors_split s a b c d t p (show 611≤624 by decide)
    have hz := errors_split s a b c d t p hm
    exact (ih (n-624) (by omega) (p:=p+624) (by omega)
      (hw.later (Nat.le_add_right t 624)) (by omega)).back hm

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Lock.back
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.errors_split
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.errors_phase
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.errors_growth
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.protect_wide
