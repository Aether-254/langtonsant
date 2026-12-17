import LocalityMeter

/-!
# A one-error-per-block rate with only two possible switch exceptions
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality

open Noisy Cost Wheel Wheel.Focus

variable {s : State} {p : Box} {w : Nat → Bool} {v : Point}
  {T U P t b L : Nat}

theorem Fault.length (hf : Fault w L) : 101≤L := by
  obtain ⟨_,_,he,_⟩ := hf 0
  omega

theorem charge (hh : StandardHighwayFrom s T v) (hl : Locked s (anchor s) U P)
    (hf : Fault w L) (ht : U≤t+b) (p : Box) (k : Nat) :
    k+meter s p U t w b≤meter s p U t w (b+L*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hm := meter_mono s p U t w (show b+L*k≤b+L*k+L by omega)
    have hn : meter s p U t w (b+L*k)≠meter s p U t w (b+L*k+L) :=
      fun h => hf.reject _ (unchanged hh hl (by omega) h)
    rw [Nat.mul_succ,←Nat.add_assoc]
    omega

theorem bill (hh : StandardHighwayFrom s T v) (hl : Locked s (anchor s) U P)
    (hf : Fault w L) (ht : U≤t+b) (p : Box) (k : Nat) :
    k≤errors s p w t (b+L*k)+2 := by
  have h := charge hh hl hf ht p k
  have hm := meter_cap s p U t w (b+L*k)
  omega

theorem length_bound (hh : StandardHighwayFrom s T v) (hl : Locked s (anchor s) U P)
    (hf : Fault w L) (t : Nat) (p : Box) (n : Nat) :
    n<(U-t)+L*(errors s p w t n+3) := by
  have hL : 0<L := Nat.lt_of_lt_of_le (by decide) hf.length
  let b := U-t
  let k := (n-b)/L
  have hr : n-b<L*(k+1) := by
    have hq := Nat.mod_add_div (n-b) L
    have hg := Nat.mod_lt (n-b) hL
    dsimp only [k]
    rw [Nat.mul_succ];omega
  by_cases hb : b≤n
  · have he : b+L*k≤n := by
      have hq := Nat.mod_add_div (n-b) L
      dsimp only [k];omega
    have hx := bill hh hl hf (t:=t) (b:=b) (by dsimp [b];omega) p k
    have hm : errors s p w t (b+L*k)≤errors s p w t n := mismatch_mono _ _ he
    have hl' := Nat.mul_le_mul_left L (show k+1≤errors s p w t n+3 by omega)
    change n<b+_
    omega
  change n<b+_
  omega

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.Fault.length
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.charge
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.bill
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.length_bound
