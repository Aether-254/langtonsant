import LedgerLong
import BlackCountBound

/-!
# The actual recent-cell cache

The memory contains sites queried on [t−W,t). Start a ledger
at time T using the real contents already present then. A
distant query has no previous visit during those W steps, so
it is a miss in the ledger irrespective of color.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook.Recent
open BlackCountBound
open Mouth.Pocket.Ten (trace)
open TraceBook.Ledger
noncomputable section

def history (s : State) (W T : Nat) : Plan := fun i => recentCells s W (T+i)

def distant (s : State) (W T n : Nat) :=
  (List.range n).filter
    (fun i => decide ((run s (T+i)).pos∉recentCells s W (T+i)))

variable {s : State} {W T i n : Nat}

theorem distant_mem : i∈distant s W T n ↔
    i<n ∧ ∀ j<T+i, (run s j).pos=(run s (T+i)).pos → j+W<T+i := by
  simp only [distant,List.mem_filter,List.mem_range,decide_eq_true_eq,mem_recentCells]
  constructor
  · rintro ⟨hi,h⟩
    exact ⟨hi,fun j hj hp => Nat.lt_of_not_ge (fun hu => h ⟨j,hj,hu,hp⟩)⟩
  · rintro ⟨hi,h⟩
    refine ⟨hi,?_⟩
    rintro ⟨j,hj,hu,hp⟩
    exact Nat.not_lt_of_ge hu (h _ hj hp)

theorem capacity (s : State) (W T n : Nat) : Fits (history s W T) W n :=
  fun _ _ => recentCells_length_le _ _ _

theorem demand (s : State) (W T n : Nat) : Demand (run s T) (history s W T) n := by
  intro i _ p hp
  apply List.mem_cons.mpr
  rw [trace,←run_add]
  exact recent_next_subset s W (T+i) p hp

theorem none_extra (s : State) (W T i : Nat) :
    extra (run s T) (history s W T) i=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p hp
  cases i with
  | zero => simp [extra] at hp
  | succ i =>
    obtain ⟨he,hn⟩ := extra_mem.mp hp
    exact hn (demand s W T (i+2) i (Nat.lt_succ_self _) he)

theorem count (s : State) (W T n : Nat) :
    failures (run s T) (history s W T) n = (distant s W T n).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [failure_step,ih]
    unfold distant
    rw [List.range_succ,List.filter_append,List.length_append]
    by_cases hp : (run s (T+n)).pos∈recentCells s W (T+n) <;>
      simp [history,bill,trace,←run_add,hp]

theorem positive (s : State) (W T n : Nat) :
    n/(Cone.Bands.horizon W+1) ≤ (distant s W T n).length := by
  rw [←count]
  exact all_misses (capacity s W T n) (demand s W T n)

end
end LangtonsAnt.RangePower.Root.TraceBook.Recent
