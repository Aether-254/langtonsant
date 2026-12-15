import RecentPolicy

/-!
# Matching the release black-miss counter

The original missCount counts only black misses, not all distant
query times. Its exact ledger representation gives a two-color
alternative valid at arbitrary time T, including T<W.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook.Recent
open BlackCountBound
open Mouth.Pocket.Ten (trace rangeSize)
open TraceBook.Ledger
noncomputable section

def black (s : State) (W T n : Nat) : Int :=
  (cacheLive s W T).length + missCount s W T n

def white (s : State) (W T n : Nat) : Int :=
  (recentCells s W T).length + (distant s W T n).length - black s W T n

variable {s : State} {W T m j n : Nat}

theorem bit (s : State) (W T i : Nat) :
    ((tint (run s T) (history s W T) true i).length : Int) =
      bitInt (cacheMissBit s W (T+i)) := by
  rw [tint,none_extra,List.nil_append]
  by_cases hp : (run s (T+i)).pos∈recentCells s W (T+i)
  · simp [bill,trace,history,←run_add,hp,painted,cacheMissBit,bitInt]
  cases hc : (run s (T+i)).board (run s (T+i)).pos <;>
    simp [bill,trace,history,←run_add,hp,painted,cacheMissBit,bitInt,readColor,hc]

theorem dark (s : State) (W T n : Nat) :
    (colored (run s T) (history s W T) true n : Int)=missCount s W T n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [colored_step,Int.natCast_add,ih,bit]
    rfl

theorem black_eq (s : State) (W T n : Nat) :
    (TraceBook.Ledger.budget (run s T) (history s W T) true n : Int)=black s W T n := by
  simp only [TraceBook.Ledger.budget,black,Int.natCast_add,dark]
  simp [painted,cacheLive,history]

theorem white_eq (s : State) (W T n : Nat) :
    (TraceBook.Ledger.budget (run s T) (history s W T) false n : Int)=white s W T n := by
  have ht := budget_sum (run s T) (history s W T) n
  rw [charge,count,no_fee (demand _ _ _ _),Nat.add_zero] at ht
  have hb := black_eq s W T n
  change _ + _ = (recentCells s W T).length + _ at ht
  unfold white
  omega

theorem both (hc : Verified) (hm : m≤18) (ha : rangeSize (run s T) n≤m)
    (W : Nat) :
    n≤chart m (black s W T n).toNat ∧ n≤chart m (white s W T n).toNat := by
  rw [←black_eq,←white_eq,Int.toNat_natCast,Int.toNat_natCast]
  exact ⟨clock hc hm ha _ true,clock hc hm ha _ false⟩

theorem alternative (hc : Verified) (hm : m≤18) (hn : chart m j<n)
    (s : State) (W T : Nat) :
    m<rangeSize (run s T) n ∨
      ((j:Int)<black s W T n ∧ (j:Int)<white s W T n) := by
  by_cases ha : m<rangeSize (run s T) n
  · exact Or.inl ha
  obtain ⟨hb,hw⟩ := both hc hm (Nat.le_of_not_gt ha) W
  right
  constructor
  · by_cases hx : (black s W T n).toNat≤j
    · exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hb (cols hm hx)) hn)
    omega
  · by_cases hx : (white s W T n).toNat≤j
    · exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hw (cols hm hx)) hn)
    omega

theorem interval (hc : Verified) (hm : m≤18) (hn : chart m j<n)
    (ha : rangeSize (run s T) n≤m) (W : Nat) :
    (j:Int)<(cacheLive s W T).length+missCount s W T n ∧
      (j:Int)+(cacheLive s W T).length+missCount s W T n <
        (recentCells s W T).length+(distant s W T n).length := by
  obtain ⟨hb,hw⟩ := (alternative hc hm hn s W T).resolve_left (Nat.not_lt_of_ge ha)
  unfold white black at hw
  exact ⟨hb,by omega⟩

end
end LangtonsAnt.RangePower.Root.TraceBook.Recent
