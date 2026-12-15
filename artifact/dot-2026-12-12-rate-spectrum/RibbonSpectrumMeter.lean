import RibbonSpectrumBlock

/-!
# Extending complete-block costs to any window

The left endpoint may predate the periodic tail by at most U
ticks. The final incomplete block costs at most another B ticks.
Every departure contributes at most the indicated meter weight.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum

open Signal

structure Meter where
  tick : Nat
  mark : Nat
  miss : Nat

def Meter.weight (x : Meter) := x.tick+x.mark+x.miss

def Meter.value (x : Meter) (s : State) (a b c d : Int) (t p n : Nat) :=
  x.tick*n+x.mark*(events s a b c d t n).length+x.miss*errors s a b c d t p n

theorem Meter.add (x : Meter) (s : State) (a b c d : Int) (t p n m : Nat) :
    x.value s a b c d t p (n+m)=x.value s a b c d t p n+
      x.value s a b c d (t+n) (p+n) m := by
  have hh := count_add (record s a b c d) t n m
  change (events s a b c d t (n+m)).length=(events s a b c d t n).length+
    (events s a b c d (t+n) m).length at hh
  unfold value
  rw [errors_add,hh,Nat.mul_add,Nat.mul_add,Nat.mul_add]
  omega

theorem Meter.bound (x : Meter) (s : State) (a b c d : Int) (t p n : Nat) :
    x.value s a b c d t p n≤x.weight*n := by
  have hm : (events s a b c d t n).length≤n := count_le _ _ _
  have he : errors s a b c d t p n≤n :=
    Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
  rw [value,weight,Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ hm))
    (Nat.mul_le_mul_left _ he)

theorem extend {s : State} {a b c d : Int} {B U : Nat} (x y : Meter) (hb : 0<B)
    (h : ∀ t≥U, ∀ p, x.value s a b c d t p B≤y.value s a b c d t p B)
    (t p n : Nat) :
    x.value s a b c d t p n≤y.value s a b c d t p n+x.weight*(U+B) := by
  have aux (t p n : Nat) (ht : U≤t) :
      x.value s a b c d t p n≤y.value s a b c d t p n+x.weight*B := by
    induction n using Nat.strongRecOn generalizing t p with
    | ind n ih =>
      by_cases hn : B≤n
      · have hx := h t ht p
        have hy := ih (n-B) (by omega) (t+B) (p+B) (by omega)
        rw [show n=B+(n-B) by omega,Meter.add,Meter.add]
        omega
      have hh := Nat.le_trans (x.bound s a b c d t p n)
        (Nat.mul_le_mul_left x.weight (show n≤B by omega))
      omega
  by_cases hn : U≤n
  · have hx := x.bound s a b c d t p U
    have hy := aux (t+U) (p+U) (n-U) (by omega)
    rw [show n=U+(n-U) by omega,Meter.add,Meter.add,Nat.mul_add]
    omega
  have hh := Nat.le_trans (x.bound s a b c d t p n)
    (Nat.mul_le_mul_left x.weight (show n≤U+B by omega))
  omega

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Meter.add
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Meter.bound
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.extend
