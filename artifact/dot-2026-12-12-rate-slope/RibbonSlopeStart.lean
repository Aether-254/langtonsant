import RibbonPhaseSlope

/-!
# Arbitrary phase and enclosure size

An initial offset of at most 103 ticks aligns the comparison.
Each clean full period buys 2 units on both axes; an erroneous
one pays its own 104 ticks. Thus the 52-unit width requirement
costs at most 26 clean periods, even starting at zero span.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Charges

variable {s : State} {a b c d : Int} {t p n q : Nat}

theorem protect_start (hs : InkRectangle s a b c d) (hp : p%104=14)
    (hx : 52≤width s a b t+2*q)
    (hy : 52≤width (rotateState .east s) c d t+2*q)
    (hn : 260*errors s a b c d t p n+554+104*q≤n) : Pin s a b c d t p n := by
  induction n using Nat.strongRecOn generalizing t p q with
  | ind n ih =>
    by_cases hq : q=0
    · exact protect_wide hs hp ⟨by omega,by omega⟩ (by omega)
    have hm : 104≤n := by omega
    have hh := errors_split s a b c d t p hm
    apply Pin.back _ hm
    by_cases he : errors s a b c d t p 104=0
    · have hu := (zero_errors.mp he).first
      exact ih (n-104) (by omega) (p:=p+104) (q:=q-1) (by omega)
        (by omega) (by omega) (by omega)
    have h₁ := width_mono s a b (Nat.le_add_right t 104)
    have h₂ := width_mono (rotateState .east s) c d (Nat.le_add_right t 104)
    exact ih (n-104) (by omega) (p:=p+104) (q:=q) (by omega)
      (by omega) (by omega) (by omega)

theorem protect_align (hs : InkRectangle s a b c d)
    (hx : 52≤width s a b t+2*q)
    (hy : 52≤width (rotateState .east s) c d t+2*q)
    (hn : 260*errors s a b c d t p n+657+104*q≤n) : Pin s a b c d t p n := by
  let m := (118-p%104)%104
  have hp : (p+m)%104=14 := by unfold m;omega
  have hm : m≤103 := by unfold m;omega
  have hj : m≤n := by omega
  have h₁ := width_mono s a b (Nat.le_add_right t m)
  have h₂ := width_mono (rotateState .east s) c d (Nat.le_add_right t m)
  have hb := errors_split s a b c d t p hj
  apply Pin.back _ hj
  exact protect_start hs hp (q:=q) (by omega) (by omega) (by omega)

theorem protect (hs : InkRectangle s a b c d)
    (hn : 260*errors s a b c d t p n+3361≤n) : Pin s a b c d t p n :=
  protect_align hs (q:=26) (by omega) (by omega) (by omega)

theorem protect_prefix (hs : InkRectangle s a b c d)
    (hn : 260*errors s a b c d t p n+3361≤n) :
    Pin s a b c d t p (260*errors s a b c d t p n+3361) := by
  apply protect hs
  have := errors_split s a b c d t p hn
  omega

end LangtonsAnt.FinitePassage.Span.Ribbon.Charges

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Charges.protect_start
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Charges.protect_align
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Charges.protect
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Charges.protect_prefix
