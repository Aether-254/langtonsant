import SlideOverlap

/-!
# Spacing of low-support windows

Consider windows of the maximum possible length for m+1 sites.
If two such windows start too close, their union requires at
least m+2 sites while the overlap already needs m+1. Their two
individual support sizes cannot both be at most m+1.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook.Slide
open Mouth.Pocket.Ten (rangeSize)

def gap (m : Nat) := cap (m+1) - cap m

def Tight (m : Nat) (s : State) (i : Nat) :=
  rangeSize (run s i) (cap (m+1))≤m+1

variable {s : State} {m i j L d : Nat}

theorem positive (hm : m+1≤18) : 0<gap m :=
  Nat.sub_pos_of_lt (strict (Nat.lt_succ_self m) hm 7)

theorem bond (hc : Verified) (hm : m+1≤18)
    (hu : cap (m+1)<L+d) (ho : cap m<L-d) (s : State) :
    2*(m+1)+1 ≤ rangeSize s L + rangeSize (run s d) L := by
  have hh := equal_span s (d:=d) (L:=L) (by omega)
  have h₁ := cost hc hm hu s
  have h₂ := cost hc (m:=m) (by omega) ho (run s d)
  omega

theorem separated (hc : Verified) (hm : m+1≤18)
    (hi : Tight m s i) (hj : Tight m s j) (hlt : i<j) :
    gap m≤j-i := by
  apply Nat.le_of_not_lt
  intro he
  unfold gap at he
  have ht := bond hc hm (d:=j-i) (L:=cap (m+1)) (by omega) (by omega) (run s i)
  rw [←run_add,Nat.add_sub_of_le (by omega : i≤j)] at ht
  unfold Tight at hi hj
  omega

theorem adjacent (hc : Verified) (hm : m+1≤18)
    (hi : Tight m s i) (hj : i<j) (hd : j-i<gap m) :
    m+2≤rangeSize (run s j) (cap (m+1)) :=
  Nat.lt_of_not_ge (fun he => Nat.not_lt_of_ge (separated hc hm hi he hj) hd)

theorem slots {g : Nat} (hg : 0<g) (h : g≤j-i) : i/g < j/g := by
  have ht := Nat.div_mul_le_self i g
  apply (Nat.le_div_iff_mul_le hg).mpr
  rw [Nat.succ_mul]
  omega

theorem different (hc : Verified) (hm : m+1≤18)
    (hi : Tight m s i) (hj : Tight m s j) (hn : i≠j) :
    i/gap m≠j/gap m := by
  rcases Nat.lt_or_gt_of_ne hn with h|h
  · exact Nat.ne_of_lt (slots (positive hm) (separated hc hm hi hj h))
  · exact Nat.ne_of_gt (slots (positive hm) (separated hc hm hj hi h))

end LangtonsAnt.RangePower.Root.TraceBook.Slide
