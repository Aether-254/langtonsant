import StrideSamples
import StrideCert
import StrideCorners
import Duo

/-!
# Sharp strided coverage and exterior pressure

The sharpness statement is for one residue class. Summing the four
classes gives a lower bound, not an exact full-window profile.
-/

namespace LangtonsAnt.RangePower.Root.Stride
open Phase
open Mouth.Pocket.Ten (rangeSize)

variable {m n k : Nat} {A : List Point} {C : Hue}

theorem exact_stride (hm : 0<m) (hu : m≤3) :
    (∃ s A, Canonical s ∧ FiniteSupport s.board ∧ A.length≤m ∧ Covers A s k)
      ↔ k<5*m := exact_of checked trial hm hu

theorem exact_color (hm : 0<m) (hu : m≤3) (C : Hue) :
    (∃ s, FiniteSupport s.board ∧ (part C (sites s n)).length≤m) ↔ n<20*m :=
  budget_of checked late_trial hm hu C

theorem color_window (hm : 0<m) (hu : m≤3) (hn : 20*m≤n)
    (s : State) (T : Nat) (C : Hue) :
    m+1≤(part C (sites (run s T) n)).length :=
  every_of checked hm hu hn _ C

theorem sixteen (s : State) (T : Nat) :
    16≤rangeSize (run s T) 60 :=
  range_of checked (by decide : 0<3) (Nat.le_refl _) (Nat.le_refl _) _

theorem missing (hm : 0<m) (hu : m≤3) (ha : A.length≤m)
    (he : ∀ z∈A, hue z=C) (s : State) (n : Nat) :
    inside A s n + freq C s n/(5*m) ≤ freq C s n :=
  losses_exact checked hm hu ha he s n

theorem escape (A : List Point) (s : State) (n : Nat) :
    (16-A.length)*(n/60) ≤ outside A s n :=
  pressure checked (by decide : 0<3) (Nat.le_refl _) A s n

theorem mixed (ha : 8≤A.length) (hb : A.length≤12) (s : State) (n : Nat) :
    (12-A.length)*pairFee n + (A.length-8)*(n/60) ≤ outside A s n :=
  interpolate checked Duo.checked ha hb s n

theorem exterior (A : List Point) (s : State) (n : Nat) :
    (44-3*A.length)*(n-59)≤120*outside A s n :=
  slope checked Duo.checked A s n

theorem eleven (ha : A.length≤11) (s : State) (n : Nat) :
    11*(n-59)≤120*outside A s n :=
  Nat.le_trans (Nat.mul_le_mul_right _ (show 11≤44-3*A.length by omega))
    (exterior A s n)

end LangtonsAnt.RangePower.Root.Stride
