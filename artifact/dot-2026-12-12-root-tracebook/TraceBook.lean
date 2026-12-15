import BookCert
import BookTrials
import BookCorners
import BookSlope

/-!
# Exact short contiguous coverage and temporal exterior prices

All windows are half-open on query times, not including the extra
terminal position. The limited color budget is measured at the
start of the window. The upper bounds never require a finite board.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook
open Picket.Time (Covers)
open Phase (outside)
open Mouth.Pocket.Ten (rangeSize)

variable {s : State} {A F : List Point} {b : Bool} {m n M q a d K : Nat}

theorem exact_ink (hm : m≤18) :
    (∃ t, InkAtMost t M ∧ rangeSize t n≤m) ↔ n≤chart m M :=
  exact_of checked trials hm

theorem exact_free (hm : m≤18) :
    (∃ t, rangeSize t n≤m) ↔ n≤cap m :=
  free_of checked trials hm

theorem canonical (hm : m≤18) (M : Nat) :
    ∃ t, Canonical t ∧ InkAtMost t M ∧ rangeSize t (chart m M)=m :=
  attain checked trials hm M

theorem threshold (hm : m≤18) :
    (∃ t, InkAtMost t M ∧ rangeSize t (cap m)≤m) ↔ ink m≤M :=
  ink_of checked trials hm

theorem window (s : State) (T n : Nat) (hm : m≤18)
    (ha : A.length≤m) (hl : F.length≤M) (hf : Sparse (run s T) A b F)
    (h : ∀ i<n, (run s (T+i)).pos∈A) :
    n≤chart m M := by
  apply upper checked hm ha hl hf
  intro i hi
  have ht := h i hi
  rw [run_add] at ht
  exact ht

theorem both_colors (hm : m≤18) (ha : rangeSize s (cap m)≤m) (b : Bool) :
    ink m≤((sites s (cap m)).filter (fun p => s.board p==b)).length :=
  bits_of checked hm ha b

theorem min_nineteen (s : State) (T : Nat) (hn : 56≤n) :
    19≤rangeSize (run s T) n :=
  cost checked (Nat.le_refl 18) (show 55<n from hn) _

theorem plateau :
    ∃ t, Canonical t ∧ InkAtMost t 8 ∧
      ∀ n, 56≤n → n≤62 → rangeSize t n=19 :=
  plateau_of checked nineteen

theorem sixty :
    (∀ t T, 19≤rangeSize (run t T) 60) ∧
    ∃ t, Canonical t ∧ InkAtMost t 8 ∧ rangeSize t 60=19 := by
  obtain ⟨t,hs,hi,ht⟩ := plateau
  exact ⟨fun u T => min_nineteen u T (by decide),t,hs,hi,ht 60 (by decide) (by decide)⟩

theorem occupancy (hm : m≤18) (hr : (a-d)*width m≤a*gain m) :
    Adaptive.Valid m a d K ↔ offset m (a-d) a≤K :=
  exact_line checked trials corners hm hr

theorem exterior (hm : m≤18) (hr : q*width m≤a*gain m) :
    (∀ t B, B.length≤m → ∀ l, q*l≤a*outside B t l+K) ↔ offset m q a≤K :=
  exact_debt checked trials corners hm hr

theorem exterior_finite (hm : m≤18) (hr : q*width m≤a*gain m) :
    Small m q a K ↔ offset m q a≤K :=
  exact_small checked trials corners hm hr

theorem at_eleven (ha : A.length≤11) (s : State) (n : Nat) :
    7*n≤48*outside A s n+189 :=
  line checked (by decide : 11≤18) ha s n

theorem at_seventeen (ha : A.length≤17) (s : State) (n : Nat) :
    n≤28*outside A s n+47 := by
  have ht := line checked (by decide : 17≤18) ha s n
  change 2*n≤56*outside A s n+94 at ht
  omega

theorem at_eighteen (ha : A.length≤18) (s : State) (n : Nat) :
    n≤56*outside A s n+55 := by
  have ht := line checked (Nat.le_refl 18) ha s n
  change 1*n≤56*outside A s n+55 at ht
  omega

end LangtonsAnt.RangePower.Root.TraceBook
