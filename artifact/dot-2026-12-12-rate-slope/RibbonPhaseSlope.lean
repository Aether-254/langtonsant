import RibbonPin

/-!
# The 260-rate at relative phase 14

Here n in protect_index counts charge indices, not physical ticks.
A bad initial A mark pays for 104 indices; otherwise, a block
which fails to repair has at least two debits and pays for 520.
The last 34 observed departures cover the largest shifted tap.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Charges

variable {s : State} {a b c d : Int} {t p n : Nat}

theorem protect_index (hs : InkRectangle s a b c d) (hp : p%104=14)
    (hw : WideAt s a b c d t) (hn : 260*spent s a b c d t n+520≤n) :
    Pin s a b c d t p (n+34) := by
  induction n using Nat.strongRecOn generalizing t p with
  | ind n ih =>
    by_cases h₀ : record s a b c d (t+90)=true
    · by_cases he : spent s a b c d t 520≤1
      · have hu := hw.later (Nat.le_add_right t 90)
        refine ⟨90,by omega,by omega,?_,repair520 hs hw he h₀⟩
        unfold WideAt at hu
        unfold Broad
        omega
      have hz := spent_split s a b c d t (by decide) (show 520≤n by omega)
      apply Pin.back _ (show 520≤n+34 by omega)
      rw [show n+34-520=n-520+34 by omega]
      exact ih (n-520) (by omega) (p:=p+520) (by omega)
        (hw.later (Nat.le_add_right t 520)) (by omega)
    have he := first_miss h₀
    have hz := spent_split s a b c d t (by decide) (show 104≤n by omega)
    apply Pin.back _ (show 104≤n+34 by omega)
    rw [show n+34-104=n-104+34 by omega]
    exact ih (n-104) (by omega) (p:=p+104) (by omega)
      (hw.later (Nat.le_add_right t 104)) (by omega)

theorem protect_wide (hs : InkRectangle s a b c d) (hp : p%104=14)
    (hw : WideAt s a b c d t) (hn : 260*errors s a b c d t p n+554≤n) :
    Pin s a b c d t p n := by
  have he := spent_le hp s a b c d t (n-34)
  have hb : n-34+34=n := by omega
  rw [hb] at he
  have hh := protect_index (n:=n-34) hs hp hw (by omega)
  rwa [hb] at hh

end LangtonsAnt.FinitePassage.Span.Ribbon.Charges

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Charges.protect_index
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Charges.protect_wide
