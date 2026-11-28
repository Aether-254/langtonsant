import DirectionalBudget
import BallisticGeneral

/-!
# Cache tails: verified equivalences and the limit of the proposed dichotomy

Review of research round 43, sections 43.8--43.10:
* A fixed window cannot be chosen again in the reverse direction of 43.9.
  The verified finite-support equivalence below quantifies existentially over W.
* 43.8 invokes 43.7 on arbitrary boards, although fresh sites need not be white.
  The correction in 44.14 still confuses periodic candidate event locations with
  actual events: a subset of periodic locations need not have bounded gaps.
* Consequently the sublinear-to-bounded implication and the claimed arbitrary-
  state density dichotomy are not established here. No missing premise is hidden
  in the exported equivalence. The unsupported event-count estimate is unused.

The forward bounded-count implication needs no support hypothesis. It uses the
existing finite memory-key universe with the weaker eventual no-miss condition.
-/

namespace LangtonsAnt.CacheDichotomy

open BlackCountBound

def EventCount (s : State) (W N : Nat) : Int := missCount s W W (N - W)

def BoundedEvents (s : State) (W : Nat) : Prop :=
  exists B : Nat, forall N, EventCount s W N <= B

def NoMissFrom (s : State) (T W : Nat) : Prop :=
  forall n, T <= n -> cacheMissBit s W n = false

def CacheSublinear (s : State) : Prop :=
  exists W, 0 < W ∧ DirectionalBudget.SublinearInt (EventCount s W)

theorem miss_nonneg (s : State) (W a N : Nat) : 0 <= missCount s W a N :=
  DirectionalBudget.missCount_nonneg s W a N

theorem miss_mono (s : State) (W a : Nat) {n m : Nat} (h : n <= m) :
    missCount s W a n <= missCount s W a m := by
  have he := sumFrom_add (fun k => bitInt (cacheMissBit s W k)) a n (m - n)
  rw [Nat.add_sub_of_le h] at he
  have hn := miss_nonneg s W (a + n) (m - n)
  change missCount s W a m = missCount s W a n + missCount s W (a + n) (m - n) at he
  omega

theorem miss_zero_of_noMiss {s : State} {T W a : Nat}
    (h : NoMissFrom s T W) (ha : T <= a) (N : Nat) : missCount s W a N = 0 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    change missCount s W a N + bitInt (cacheMissBit s W (a + N)) = 0
    rw [ih, h _ (by omega)]
    rfl

theorem noMiss_of_count_bound (s : State) (W a B : Nat)
    (h : forall N, missCount s W a N <= B) : exists T, NoMissFrom s T W := by
  induction B with
  | zero =>
    refine ⟨a, fun n hn => ?_⟩
    have hb := h (n - a + 1)
    have hz := miss_nonneg s W a (n - a)
    change missCount s W a (n - a) + bitInt (cacheMissBit s W (a + (n - a))) <= 0 at hb
    rw [Nat.add_sub_of_le hn] at hb
    cases hc : cacheMissBit s W n <;> simp_all [bitInt]
    omega
  | succ B ih =>
    by_cases he : exists k, missCount s W a k = (B + 1 : Nat)
    · obtain ⟨k, hk⟩ := he
      refine ⟨a + k, fun n hn => ?_⟩
      have hm := miss_mono s W a (n := k) (m := n - a) (by omega)
      have hb := h (n - a + 1)
      change missCount s W a (n - a) + bitInt (cacheMissBit s W (a + (n - a))) <= _ at hb
      rw [Nat.add_sub_of_le (by omega : a <= n)] at hb
      cases hc : cacheMissBit s W n <;> simp_all [bitInt]
      omega
    · apply ih
      intro N
      have hn := h N
      have hne : missCount s W a N ≠ (B + 1 : Nat) := fun e => he ⟨N, e⟩
      omega

theorem boundedEvents_iff_eventually_noMiss (s : State) (W : Nat) :
    BoundedEvents s W ↔ exists T, NoMissFrom s T W := by
  constructor
  · rintro ⟨B, h⟩
    apply noMiss_of_count_bound s W W B
    intro N
    simpa [EventCount] using h (W + N)
  · rintro ⟨T, h⟩
    let K := missCount s W W T
    have hK : 0 <= K := miss_nonneg s W W T
    refine ⟨K.toNat, fun N => ?_⟩
    have hb : missCount s W W (N - W) <= K := by
      by_cases hn : N - W <= T
      · exact miss_mono s W W hn
      · have he := sumFrom_add (fun k => bitInt (cacheMissBit s W k)) W T (N - W - T)
        rw [Nat.add_sub_of_le (by omega : T <= N - W)] at he
        have hz := miss_zero_of_noMiss h (a := W + T) (by omega) (N - W - T)
        change missCount s W W (N - W) = K + missCount s W (W + T) (N - W - T) at he
        omega
    change missCount s W W (N - W) <= _
    omega

theorem reads_of_key_noMiss {s t : State} {n m W : Nat}
    (hs : cacheMissBit s W n = false) (ht : cacheMissBit t W m = false)
    (hk : memoryKey s n W = memoryKey t m W) : readColor s n = readColor t m := by
  by_cases hr : exists j, j < n ∧ n <= j + W ∧ (run s j).pos = (run s n).pos
  · exact memoryKey_reads_of_recent hk hr
  by_cases hr' : exists j, j < m ∧ m <= j + W ∧ (run t j).pos = (run t m).pos
  · exact (memoryKey_reads_of_recent hk.symm hr').symm
  have hc : readColor s n = false := by simpa [cacheMissBit, mem_recentCells, hr] using hs
  have hd : readColor t m = false := by simpa [cacheMissBit, mem_recentCells, hr'] using ht
  exact hc.trans hd.symm

theorem key_future_noMiss {s : State} {T W n m : Nat} (h : NoMissFrom s T W)
    (hn : T <= n) (hm : T <= m) (hnW : W <= n) (hmW : W <= m)
    (hk : memoryKey s n W = memoryKey s m W) (k : Nat) :
    memoryKey s (n + k) W = memoryKey s (m + k) W := by
  induction k with
  | zero => exact hk
  | succ k ih =>
    exact memoryKey_step (n := n + k) (m := m + k) (by omega) (by omega) ih
      (reads_of_key_noMiss (h _ (by omega)) (h _ (by omega)) ih)

theorem positions_noMiss {s : State} {T W n m : Nat} (h : NoMissFrom s T W)
    (hn : T <= n) (hm : T <= m) (hnW : W <= n) (hmW : W <= m)
    (hk : memoryKey s n W = memoryKey s m W) (k : Nat) :
    (run s (m + k)).pos = addPoint (subPoint (run s m).pos (run s n).pos)
      (run s (n + k)).pos := by
  induction k with
  | zero => apply Prod.ext <;> simp [addPoint, subPoint] <;> omega
  | succ k ih =>
    have he := key_future_noMiss h hn hm hnW hmW hk k
    have hd : (run s (n + k)).dir = (run s (m + k)).dir := congrArg Prod.fst he
    have hc := reads_of_key_noMiss (h _ (by omega)) (h _ (by omega)) he
    simp only [Nat.add_succ, run_succ, step]
    change move (run s (m + k)).pos (turn (readColor s (m + k)) (run s (m + k)).dir) = _
    rw [← hc, ← hd, ih, move_addPoint]
    rfl

theorem periodicTail_of_noMiss {s : State} {T W : Nat} (h : NoMissFrom s T W) :
    PeriodicTail s := by
  obtain ⟨n, m, hn, hnW, hnm, hk⟩ := memoryKey_repeats s T W
  refine ⟨n, m - n, subPoint (run s m).pos (run s n).pos, by omega, ?_⟩
  intro t ht
  have hp := positions_noMiss h hn (by omega) hnW (by omega) hk (t - n)
  have hd := congrArg Prod.fst (key_future_noMiss h hn (by omega) hnW (by omega) hk (t - n))
  have ht1 : n + (t - n) = t := by omega
  have ht2 : m + (t - n) = t + (m - n) := by omega
  rw [ht1, ht2] at hp hd
  exact ⟨by simpa only [addPoint, Int.add_comm] using hp, hd.symm⟩

theorem periodicTail_of_boundedEvents {s : State} {W : Nat} (h : BoundedEvents s W) :
    PeriodicTail s := by
  obtain ⟨T, ht⟩ := (boundedEvents_iff_eventually_noMiss s W).mp h
  exact periodicTail_of_noMiss ht

theorem noMiss_of_boundedMemory {s : State} {T W : Nat} (h : BoundedMemoryFrom s T W) :
    NoMissFrom s T W := by
  intro n hn
  rcases h n hn with hr | ⟨hf, hw⟩
  · simp [cacheMissBit, (mem_recentCells s W n _).mpr hr]
  · have hb := board_unchanged_of_avoids s (run s n).pos n hf
    simp [cacheMissBit, readColor, hb, hw]

theorem noMiss_mono {s : State} {T W V : Nat} (h : NoMissFrom s T W) (hWV : W <= V) :
    NoMissFrom s T V := by
  intro n hn
  have hm := h n hn
  by_cases hc : readColor s n = true
  · have hr : (run s n).pos ∈ recentCells s W n := by simpa [cacheMissBit, hc] using hm
    obtain ⟨j, hj, hw, hp⟩ := (mem_recentCells _ _ _ _).mp hr
    have hv := (mem_recentCells s V n _).mpr ⟨j, hj, by omega, hp⟩
    simp [cacheMissBit, hv]
  · simp [cacheMissBit, hc]

theorem exists_boundedEvents_iff_periodicTail {s : State} (hs : FiniteSupport s.board) :
    (exists W, 0 < W ∧ BoundedEvents s W) ↔ PeriodicTail s := by
  constructor
  · rintro ⟨W, _, hw⟩
    exact periodicTail_of_boundedEvents hw
  · intro hp
    obtain ⟨T, W, hw⟩ := (ballistic_iff_eventuallyBoundedMemory hs).mp hp.ballistic
    refine ⟨W + 1, by omega, (boundedEvents_iff_eventually_noMiss s _).mpr ?_⟩
    exact ⟨T, noMiss_mono (noMiss_of_boundedMemory hw) (by omega)⟩

theorem sublinear_of_boundedEvents {s : State} {W : Nat} (h : BoundedEvents s W) :
    DirectionalBudget.SublinearInt (EventCount s W) := by
  obtain ⟨B, hb⟩ := h
  intro q _
  refine ⟨q * B, fun N hn => ⟨miss_nonneg _ _ _ _, ?_⟩⟩
  have hm := Int.mul_le_mul_of_nonneg_left (hb N) (show (0 : Int) <= q by omega)
  have hn' : (q : Int) * (B : Int) <= (N : Int) := by exact_mod_cast hn
  exact Int.le_trans hm hn'

theorem cacheSublinear_of_periodicTail {s : State} (hs : FiniteSupport s.board)
    (hp : PeriodicTail s) : CacheSublinear s := by
  obtain ⟨W, hW, hb⟩ := (exists_boundedEvents_iff_periodicTail hs).mpr hp
  exact ⟨W, hW, sublinear_of_boundedEvents hb⟩

end LangtonsAnt.CacheDichotomy
