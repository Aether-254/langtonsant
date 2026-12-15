import SwellSlack

/-!
# The total over-ten loss of the interior odd rows

Index i denotes the row at depth 10+2i from the lower wall. The last
such depth is W-12. On this whole range the sum of (visits-10)₊ is
bounded by the available slack. Every overloaded row costs at least
two units, since its number of visits is not 3 modulo four.
-/
namespace LangtonsAnt.RankPorts.TwinWall.Swell
open OddTransit Wall TwoCellDiagonal
variable {P : Nat} {r : Nat → Bool}

def load (P : Nat) (r : Nat → Bool) (i : Nat) :=
  visits P r (botLayer P r + (10+2*(i:Int)))

def excess (f : Nat → Nat) (n : Nat) :=
  ((List.range n).map (fun i => f i - 10)).sum

def crowded (f : Nat → Nat) (n : Nat) :=
  (List.range n).countP (fun i => decide (10 < f i))

theorem excess_succ (f : Nat → Nat) (n : Nat) :
    excess f (n+1)=excess f n+(f n-10) := by
  simp [excess,List.range_succ,List.map_append,List.sum_append]

theorem item_le (f : Nat → Nat) {i n : Nat} (hi : i<n) :
    f i ≤ 10+excess f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [excess_succ]
    by_cases he : i=n
    · subst i; omega
    · have := ih (by omega)
      omega

theorem two_each (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2)) (n : Nat) :
    2*crowded (load P r) n ≤ excess (load P r) n := by
  induction n with
  | zero => simp [crowded,excess]
  | succ n ih =>
    have ho := TwoCellDiagonal.botLayer_odd h hd
    have hm := (Pressure.odd_row h hd
      (t:=botLayer P r+(10+2*(n:Int))) (by omega) false).1
    change load P r n%4 ≠ 3 at hm
    rw [excess_succ]
    have he : crowded (load P r) (n+1) =
        crowded (load P r) n + if 10<load P r n then 1 else 0 := by
      simp [crowded,List.range_succ,List.countP_append]
    rw [he]
    split <;> omega

theorem savings (w : Word) (hv : deeper.work.good) {k : Nat} (hk : 9+2*k≤w.span) :
    3*(9+2*k)+9+inward w false (9+2*k)+excess (load w.P w.read) k ≤
    w.mass false (9+2*k) := by
  induction k with
  | zero =>
    have := lower_budget w hv (by decide) hk (by decide)
    simpa [excess] using this
  | succ k ih =>
    have := ih (by omega)
    have he := over_step w (d:=9+2*k) (by omega) (by omega) (by omega)
    rw [show 9+2*k+2=9+2*(k+1) by omega,
      show w.layerAt false (9+2*k+1) = botLayer w.P w.read + (10+2*(k:Int)) by
        simp [Word.layerAt];omega] at he
    rw [excess_succ]
    unfold load at *
    omega

theorem budget (w : Word) (tab : Sunset.Checked)
    {k n : Nat} (hn : 11≤n) (he : 9+2*k+n=w.span) :
    excess (load w.P w.read) k ≤ slack w.span w.P := by
  have := split_slack w tab (d:=9+2*k) (by omega) hn he (by omega)
  have := savings w tab.dusk (k:=k) (by omega)
  omega

theorem density (tab : Sunset.Checked)
    (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2))
    {k : Nat} (he : layerWidth P r=20+2*(k:Int)) :
    6*layerWidth P r+40+2*(excess (load P r) k:Int) ≤ (P:Int) ∧
    2*crowded (load P r) k ≤ excess (load P r) k := by
  obtain ⟨w,rfl,rfl,_,_,_⟩ := choose h hd false 0 (by omega)
  have hs : (w.span:Int)=layerWidth w.P w.read := w.span_cast
  have hb := savings w tab.dusk (k:=k) (by omega)
  have hu := upper_budget w tab.upper (n:=11) (by omega) (by decide) (by omega) (by decide)
  have hm := meet w (d:=9+2*k) (n:=11) (by omega) (by decide) (by omega)
  have hc := w.split_mass false (d:=9+2*k) (n:=11) (by omega)
  rw [Bool.not_false] at hc
  refine ⟨?_,two_each w.ok w.drift k⟩
  omega

end LangtonsAnt.RankPorts.TwinWall.Swell
