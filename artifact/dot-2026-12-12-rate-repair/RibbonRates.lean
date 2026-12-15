import RibbonLocate

/-!
# Charging the transition to the one-error regime

At width 37 an aligned defect-free 464-bit panel is decisive.
If the first 520 ticks instead cost one error, they gain at least
eight units on both axes, reducing the remaining startup debt.
Two errors pay the entire step. At width 52 we can charge only
312 ticks per error using the paired parity check.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
variable {s : State} {a b c d : Int} {t p q n j : Nat}

theorem Broad.later (h : Broad s a b c d t) (hj : t≤j) :
    Broad s a b c d j :=
  ⟨Nat.le_trans h.1 hj,Nat.le_trans h.2.1 (width_mono _ _ _ hj),
    Nat.le_trans h.2.2 (width_mono _ _ _ hj)⟩

theorem aligned_lock (hp : p%104=0) (hw : Broad s a b c d t)
    (he : errors s a b c d t p 464=0) (hn : 464≤n) :
    Lock s a b c d t p n := by
  refine ⟨0,hn,hp,hw,?_⟩
  intro i hi
  rw [Nat.add_zero,(zero_errors.mp he) _ hi,beat,beat]
  omega

def cost (q e : Nat) := min (312*e+208*q+625) (520*e+464)

private theorem pay520 {e f : Nat} (h : cost q e≤n) (he : f<e)
    (hv : ¬(q=0 ∧ 312*e+625≤n)) :
    cost (if e=f+1 then q-1 else q) f≤n-520 := by
  unfold cost at *
  split <;> omega

theorem protect_broad (hs : InkRectangle s a b c d) (hp : p%104=0)
    (hw : Broad s a b c d t)
    (hx : 52≤width s a b t+8*q) (hy : 52≤width (rotateState .east s) c d t+8*q)
    (hn : cost q (errors s a b c d t p n)≤n) : Lock s a b c d t p n := by
  induction n using Nat.strongRecOn generalizing t p q with
  | ind n ih =>
    by_cases hv : q=0 ∧ 312*errors s a b c d t p n+625≤n
    · have hh := errors_split s a b c d t p (show 14≤n by omega)
      have hu : WideAt s a b c d t := ⟨by omega,by omega⟩
      exact (protect_wide hs (p:=p+14) (by omega)
        (hu.later (Nat.le_add_right t 14)) (n:=n-14) (by omega)).back (by omega)
    have h₀ : 464≤n := by unfold cost at hn;omega
    by_cases he : errors s a b c d t p 464=0
    · exact aligned_lock hp hw he h₀
    have hr := errors_split s a b c d t p h₀
    have hm : 520≤n := by unfold cost at hn;omega
    have ha := errors_split s a b c d t p (show 464≤520 by decide)
    have hb := errors_split s a b c d t p hm
    have hc := pay520 (f:=errors s a b c d (t+520) (p+520) (n-520)) hn (by omega) hv
    have hg := errors_growth s a b c d t p 5
    dsimp only at hg
    rw [show 104*5=520 by decide] at hg
    have h₁ := width_mono s a b (Nat.le_add_right t 520)
    have h₂ := width_mono (rotateState .east s) c d (Nat.le_add_right t 520)
    apply Lock.back _ hm
    exact ih (n-520) (by omega) (p:=p+520) (by omega) (hw.later (Nat.le_add_right t 520))
      (by split <;> omega) (by split <;> omega) hc

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Broad.later
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.aligned_lock
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.protect_broad
