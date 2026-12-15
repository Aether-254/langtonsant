import RecentColor
import EndGrowth

/-!
# Terminal black concentration and evictions

For positive W, the black live cache at the end plus all charged
black evictions controls the number of black queried sites on
the terminal board. At the start the analogous budget is exactly
the initial black live cache plus all black misses.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook.Recent
open BlackCountBound
open Mouth.Pocket.Ten (trace rangeSize)
open Mouth.Pocket.Ten.Track (seen_nodup)
open Picket.Time (seen_cover)
open TraceBook.Endpoints (panel growth finish)
noncomputable section

def terminal (s : State) (W T n : Nat) : Int :=
  (cacheLive s W (T+n)).length + evictionCount s W T n

variable {s : State} {W T m j n : Nat}

theorem cache_change (s : State) (hW : 0<W) (T n : Nat) :
    terminal s W T n = black s W T n + wordGrowthInt n (readColor (run s T)) := by
  have ht := cache_balance_interval s hW T n
  have he : sumFrom (fun i => turnMass (readColor s i)) T n =
      wordGrowthInt n (readColor (run s T)) := by
    simp only [sumFrom_eq_range,turnMass_eq_turnSign,wordGrowthInt_eq_sum_turnSign,
      readColor,run_add]
  rw [he] at ht
  unfold terminal black evictionCount missCount
  omega

theorem begin_count (s : State) (W T n : Nat) :
    ((panel (run s T) (sites (run s T) n) true).length : Int) ≤ black s W T n := by
  rw [←black_eq]
  let t := run s T
  let A := history s W T
  let F := Ledger.painted t true (A 0) ++ Ledger.collect (Ledger.tint t A true) n
  have hn : (panel t (sites t n) true).Nodup := (seen_nodup (trace t) n).filter _
  have hh : panel t (sites t n) true ⊆ F := by
    intro p hp
    obtain ⟨ha,hb⟩ := List.mem_filter.mp hp
    exact Ledger.initial t A true n p ha (by simpa using hb)
  have ht := hn.length_le_of_subset hh
  unfold F at ht
  rw [List.length_append] at ht
  exact Int.ofNat_le.mpr ht

theorem end_count (s : State) (hW : 0<W) (T n : Nat) :
    ((panel (run (run s T) n) (sites (run s T) n) true).length : Int) ≤
      terminal s W T n := by
  have ht := growth (seen_cover (run s T) n) (seen_nodup (trace (run s T)) n)
  have hu := begin_count s W T n
  rw [cache_change s hW]
  unfold sites at hu ⊢
  omega

theorem spill (hc : Verified) (hW : 0<W) (hm : m≤18)
    (ha : rangeSize (run s T) n≤m) :
    n≤chart m (terminal s W T n).toNat := by
  have hu := end_count s hW T n
  unfold sites at hu
  exact Nat.le_trans (finish hc hm ha (seen_cover _ _) true) (cols hm (by omega))

theorem joint (hc : Verified) (hW : 0<W) (hm : m≤18)
    (hn : chart m j<n) (ha : rangeSize (run s T) n≤m) :
    (j:Int)<black s W T n ∧ (j:Int)<terminal s W T n := by
  refine ⟨((alternative hc hm hn s W T).resolve_left (Nat.not_lt_of_ge ha)).1,?_⟩
  by_cases hh : (terminal s W T n).toNat≤j
  · exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (spill hc hW hm ha) (cols hm hh)) hn)
  omega

theorem events (hc : Verified) (hW : 0<W) (hm : m≤18)
    (hn : chart m j<n) (ha : rangeSize (run s T) n≤m) :
    (j:Int)+1-W≤missCount s W T n ∧ (j:Int)+1-W≤evictionCount s W T n := by
  obtain ⟨hb,ht⟩ := joint hc hW hm hn ha
  have he := cacheLive_length_le s W T
  have hh := cacheLive_length_le s W (T+n)
  unfold black at hb
  unfold terminal at ht
  omega

end
end LangtonsAnt.RangePower.Root.TraceBook.Recent
