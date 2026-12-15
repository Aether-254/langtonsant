import RibbonRates

/-!
# Paying the initial width from inside the observation

Skip two ticks and less than one full period for alignment.
Each of 18 clean 104-bit blocks buys two units on each axis;
a failed block is charged as an error without any width gain.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
variable {s : State} {a b c d : Int} {t p q n : Nat}

theorem protect_start (hs : InkRectangle s a b c d) (hp : p%104=0)
    (ht : 4≤t+104*q) (hx : 37≤width s a b t+2*q)
    (hy : 37≤width (rotateState .east s) c d t+2*q)
    (hn : cost 2 (errors s a b c d t p n)+104*q≤n) : Lock s a b c d t p n := by
  induction n using Nat.strongRecOn generalizing t p q with
  | ind n ih =>
    by_cases hq : q=0
    · exact protect_broad hs hp (q:=2) ⟨by omega,by omega,by omega⟩
        (by omega) (by omega) (by omega)
    have hm : 104≤n := by omega
    have hh := errors_split s a b c d t p hm
    apply Lock.back _ hm
    by_cases he : errors s a b c d t p 104=0
    · have hu := (zero_errors.mp he).first
      exact ih (n-104) (by omega) (p:=p+104) (q:=q-1) (by omega) (by omega)
        (by omega) (by omega) (by unfold cost at *;omega)
    have h₁ := width_mono s a b (Nat.le_add_right t 104)
    have h₂ := width_mono (rotateState .east s) c d (Nat.le_add_right t 104)
    exact ih (n-104) (by omega) (p:=p+104) (q:=q) (by omega) (by omega)
      (by omega) (by omega) (by unfold cost at *;omega)

def budget (e : Nat) := min (312*e+3018) (520*e+2441)

theorem protect (hs : InkRectangle s a b c d)
    (hn : budget (errors s a b c d t p n)≤n) : Lock s a b c d t p n := by
  let m := 2+delay (p+2)
  obtain ⟨hd,he⟩ := delay_spec (p+2)
  have hm : 2≤m ∧ m≤105 := by unfold m;omega
  have hj : m≤n := by unfold budget at hn;omega
  have hl : t+2≤t+m := by omega
  have hx := Nat.le_trans (one_column s a b t) (width_mono _ _ _ hl)
  have hy := Nat.le_trans (one_column (rotateState .east s) c d t) (width_mono _ _ _ hl)
  have hb := errors_split s a b c d t p hj
  apply Lock.back _ hj
  apply protect_start hs (q:=18) (by unfold m;omega) (by omega) (by omega) (by omega)
  unfold budget at hn
  unfold cost
  omega

theorem budget_mono {e f : Nat} (he : e≤f) : budget e≤budget f := by
  unfold budget
  omega

theorem protect_prefix (hs : InkRectangle s a b c d)
    (hn : budget (errors s a b c d t p n)≤n) :
    Lock s a b c d t p (budget (errors s a b c d t p n)) := by
  apply protect hs
  apply budget_mono
  have := errors_split s a b c d t p hn
  omega

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.protect_start
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.protect
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.budget_mono
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.protect_prefix
