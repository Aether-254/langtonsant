import SlidePatches
import TraceBook

/-!
# Short-window overlap, interpolation, and fresh-site consequences

Starts and queried positions are half-open ranges. The sum of
support sizes counts a site once for each window containing it.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook.Slide
open Mouth.Pocket.Ten (rangeSize trace)
open Picket.Time (Covers)

variable {s : State} {i j m : Nat} {A : List Point}

theorem sparse_starts (hi : rangeSize (run s i) 55≤18)
    (hj : rangeSize (run s j) 55≤18) (hlt : i<j) :
    8≤j-i := by
  rw [show 55=cap (17+1) by decide] at hi hj
  exact separated checked (s:=s) (m:=17) (i:=i) (j:=j) (by decide) hi hj hlt

theorem rare (s : State) (T n : Nat) :
    (lows 17 (run s T) n).length≤(n+7)/8 := by
  have h := quota checked (m:=17) (by decide) (run s T) n
  change (lows 17 (run s T) n).length≤(n+8-1)/8 at h
  rwa [show n+8-1=n+7 by omega] at h

theorem load_eight (s : State) (T : Nat) :
    151≤load (run s T) 55 8 :=
  fourth checked (L:=55) (by decide) (by decide) (run s T)

theorem eight_price (s : State) (T : Nat) (B : Nat → List Point)
    (h : ∀ i<8, (B i).length≤18) :
    7≤errors B (run s T) 55 8 :=
  eight checked (run s T) h (by decide : 48≤55) (by decide)

theorem squeeze :
    ∃ t, Canonical t ∧ InkAtMost t 8 ∧ 151≤load t 55 8 ∧ load t 55 8≤152 :=
  nearly checked nineteen

theorem two_new (hm : m≤16) (he : m%2=0)
    (ha : A.length≤m) (h : Covers s (cap m) A) :
    trace s (cap m)∉A ∧ trace s (cap m+1)∉A ∧ trace s (cap m)≠trace s (cap m+1) :=
  fresh_two checked hm he ha h

theorem two_shift (hm : m≤16) (he : m%2=0) (hp : 4≤m)
    (ha : rangeSize s (cap m)≤m) : m+2≤rangeSize (run s 2) (cap m) :=
  jump checked hm he hp ha

end LangtonsAnt.RangePower.Root.TraceBook.Slide
