import RankedSeven
import WideHorizon

/-!
# Padding at an unexposed seam

For a period P below a horizon H we cannot replace the full period by a
longer one. Instead insert the missing H-P units of clock time
immediately before a chosen phase. This preserves rank order and
gaps. Away from the single broken incoming edge every ordinary
transition now has exactly the offset used by the H-step checker.
Only a proper prefix of cuts is needed, so the chosen phase can
be on the opposite wall.
-/

namespace LangtonsAnt.RankPorts
open TwoCellDiagonal

structure WideWord where
  P : Nat
  read : Nat → Bool
  ok : ConsistentWord P read
  drift : wordDrift P read = (2,-2)
  horizon : WideHorizon
  limit : P ≤ horizon.ticks
  cut : Nat
  cut_lt : cut < P

namespace WideWord
variable (w : WideWord)

def cutLayer := layer (wordPos w.read w.cut)

def aliasTime (i : Nat) : Nat := i + (if w.cut ≤ i then w.horizon.ticks-w.P else 0)

def clock (i : Nat) := (w.aliasTime i : Int) - w.horizon.ticks * Drift.lift (2,-2) (wordPos w.read i)

def balanced (i : Nat) :=
  (w.aliasTime i : Int) - w.horizon.half * (wordPos w.read i).1

theorem balanced_eq (i : Nat) :
    w.balanced i = w.clock i - w.horizon.half * ((wordPos w.read i).1%2) := by
  have hh : (w.horizon.ticks : Int)=w.horizon.half*2 := by
    have := w.horizon.multiple
    unfold WideHorizon.half
    omega
  have hx : (wordPos w.read i).1=2*((wordPos w.read i).1/2)+(wordPos w.read i).1%2 := by omega
  unfold balanced clock
  rw [show Drift.lift (2,-2) (wordPos w.read i)=(wordPos w.read i).1/2 from rfl]
  rw [hh,show w.horizon.half*2*((wordPos w.read i).1/2)=
    w.horizon.half*(2*((wordPos w.read i).1/2)) by ac_rfl]
  have he := congrArg (fun n : Int => w.horizon.half*n) hx
  rw [Int.mul_add] at he
  omega

theorem pos : 0 < w.P := Nat.zero_lt_of_lt w.cut_lt

theorem period : w.P % 4 = 0 := period_mod_four_eq_zero w.ok w.drift

private theorem monotone {i j : Nat} (hi : i < w.P) (hj : j < w.P)
    (h : Drift.stableTime (2,-2) w.P w.read i < Drift.stableTime (2,-2) w.P w.read j) :
    w.clock i < w.clock j := by
  let a := Drift.lift (2,-2) (wordPos w.read i)
  let b := Drift.lift (2,-2) (wordPos w.read j)
  change (i : Int) - w.P * a < (j : Int) - w.P * b at h
  change (w.aliasTime i : Int) - w.horizon.ticks*a < (w.aliasTime j : Int) - w.horizon.ticks*b
  have hlim := w.limit
  unfold aliasTime
  by_cases h₁ : b < a
  · have he := Int.mul_le_mul_of_nonneg_left (show b+1 ≤ a by omega)
      (show 0 ≤ (w.horizon.ticks : Int) by omega)
    rw [Int.mul_add, Int.mul_one] at he
    split <;> split <;> omega
  · by_cases h₂ : b = a
    · rw [h₂] at h ⊢
      split <;> split <;> omega
    · have hh : a+1 ≤ b := by omega
      have he := Int.mul_le_mul_of_nonneg_left hh (show 0 ≤ (w.P : Int) by omega)
      rw [Int.mul_add, Int.mul_one] at he
      omega

private theorem horizontal_clock (i : Nat) :
    (2 * (wordPos w.read i).1 -
      (if (inDir w.read i).horizontal then (1 : Int) else 0) - (i : Int)) % 4 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (2 * (move (wordPos w.read i) (turn (w.read i) (inDir w.read i))).1 -
      (if (turn (w.read i) (inDir w.read i)).horizontal then (1 : Int) else 0) -
      ((i+1 : Nat) : Int)) % 4 = 0
    cases hd : inDir w.read i <;> cases hc : w.read i <;>
      simp only [hd, turn, Bool.false_eq_true, ↓reduceIte, Direction.horizontal,
        Direction.left, Direction.right, move] at ih ⊢ <;> omega

private theorem gap {i j : Nat} {t : Int} {r : Bool}
    (hi : i ∈ classPhases2 w.P w.read t r) (hj : j ∈ classPhases2 w.P w.read t r)
    (hij : Drift.stableRank w.P w.read i < Drift.stableRank w.P w.read j) :
    w.clock i + 4 ≤ w.clock j := by
  obtain ⟨hi', hci⟩ := Drift.mem_classPhases.mp hi
  obtain ⟨hj', hcj⟩ := Drift.mem_classPhases.mp hj
  have hlt := (Drift.stableRank_lt_iff_stableTime_lt w.drift
    drift_two_negTwo_ne_zero hi' hj' (hci.trans hcj.symm)).mp hij
  have xi := w.horizontal_clock i
  have xj := w.horizontal_clock j
  obtain ⟨_, hti, hri⟩ := mem_classPhases2.mp hi
  obtain ⟨_, htj, hrj⟩ := mem_classPhases2.mp hj
  rw [inDir_horizontal_eq, hti] at xi
  rw [inDir_horizontal_eq, htj] at xj
  have hl := w.monotone hi' hj' hlt
  have hp := w.period
  have hlim := w.limit
  have hw := w.horizon.multiple
  have align (n : Int) : ((w.horizon.ticks : Int)*n)%4 = 0 := by
    rw [Int.mul_emod, show (w.horizon.ticks : Int)%4 = 0 by omega, Int.zero_mul]; rfl
  have ma := align (Drift.lift (2,-2) (wordPos w.read i))
  have mb := align (Drift.lift (2,-2) (wordPos w.read j))
  clear align
  unfold clock aliasTime at hl ⊢
  cases r
  · rw [lane_eq_false_iff] at hri hrj
    split at hl <;> split at hl <;> simp_all only [↓reduceIte] <;> omega
  · simp only [lane, decide_eq_true_eq] at hri hrj
    split at hl <;> split at hl <;> simp_all only [↓reduceIte] <;> omega

private theorem rank_spec {k : Nat} {t : Int} {r : Bool}
    (hk : k < classMult w.P w.read t r) :
    phaseOfRank w.P w.read t r k ∈ classPhases2 w.P w.read t r ∧
    Drift.stableRank w.P w.read (phaseOfRank w.P w.read t r k) = k := by
  obtain ⟨i, hi, he⟩ := Drift.stableRank_surjective_on_class
    (c := classRep t r) w.drift drift_two_negTwo_ne_zero hk
  let l := (classPhases2 w.P w.read t r).filter fun j =>
    decide (Drift.stableRank w.P w.read j = k)
  have h : i ∈ l := List.mem_filter.mpr ⟨hi, decide_eq_true he⟩
  have hh : l.headD 0 ∈ l := by
    cases hl : l with
    | nil => exact False.elim (List.ne_nil_of_mem h hl)
    | cons a tl => exact List.mem_cons_self
  obtain ⟨ha, hb⟩ := List.mem_filter.mp hh
  exact ⟨ha, of_decide_eq_true hb⟩

theorem mem_ranked {i : Nat} {t : Int} {r : Bool}
    (hi : i ∈ rankedClassPhases w.P w.read t r) :
    i ∈ classPhases2 w.P w.read t r := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi
  exact (w.rank_spec (List.mem_range.mp hk)).1

theorem ranked_perm (t : Int) (r : Bool) :
    (rankedClassPhases w.P w.read t r).Perm (classPhases2 w.P w.read t r) := by
  have h := (Drift.stableRank_map_perm_range (c := classRep t r)
    w.drift drift_two_negTwo_ne_zero).symm.map (phaseOfRank w.P w.read t r)
  rw [List.map_map] at h
  have he :
      (classPhases2 w.P w.read t r).map (phaseOfRank w.P w.read t r ∘
        Drift.stableRank w.P w.read) = classPhases2 w.P w.read t r := by
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro i hi
    have hk := Drift.stableRank_lt_class_length w.drift drift_two_negTwo_ne_zero hi
    obtain ⟨ha, hb⟩ := w.rank_spec (t := t) (r := r) hk
    exact Drift.stableRank_injective_on_class w.drift drift_two_negTwo_ne_zero ha hi hb
  exact h.trans (List.Perm.of_eq he)

def event (side : Bool) (i : Nat) : Event Int :=
  ⟨w.balanced i, alpha w.read i == side, beta w.read i == side⟩

def row (side : Bool) (t : Int) : Row Int :=
  fun r => (rankedClassPhases w.P w.read t r).map (w.event side)

private theorem exits {t : Int} {r : Bool} {i : Nat} (s : Bool)
    (hi : i ∈ classPhases2 w.P w.read t r) :
    (w.event s i).exits = ((w.event s i).enters ^^
      (parity t ^^ decide (Drift.stableRank w.P w.read i % 2 = 1))) := by
  rw [← Drift.consistentWord_stableRank_color w.ok (mem_classPhases2.mp hi).1]
  have eq (d : Direction) (b : Bool) :
      (decide (turn b d = .north ∨ turn b d = .east) == s) =
      ((decide (d = .south ∨ d = .west) == s) ^^ ((!d.horizontal) ^^ b)) := by
    cases d <;> cases b <;> cases s <;> rfl
  have hp : parity t = !(inDir w.read i).horizontal := by
    rw [inDir_horizontal_eq, (mem_classPhases2.mp hi).2.1]
    by_cases h : t % 2 = 0
    · simp [parity, h]
    · simp [parity, show t % 2 = 1 by omega]
  rw [hp]
  exact eq (inDir w.read i) (w.read i)

theorem legal (side : Bool) (t : Int) : Legal (parity t) (w.row side t) := by
  intro r
  constructor
  · rw [alternating_iff]
    intro k hk
    simp only [row, rankedClassPhases, List.length_map, List.length_range] at hk
    obtain ⟨hi, he⟩ := w.rank_spec hk
    simp only [row, rankedClassPhases, List.getElem_map, List.getElem_range]
    simpa only [he] using w.exits side hi
  · rw [Gapped, row, rankedClassPhases, List.pairwise_map, List.pairwise_map,
      List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.getElem_range, List.getElem_range]
    rw [List.length_range] at hi hj
    obtain ⟨hi, ei⟩ := w.rank_spec hi
    obtain ⟨hj, ej⟩ := w.rank_spec hj
    have hg := w.gap hi hj (by rw [ei, ej]; exact hij)
    have hri := (mem_classPhases2.mp hi).2.2
    have hrj := (mem_classPhases2.mp hj).2.2
    have he : (wordPos w.read (phaseOfRank w.P w.read t r i)).1%2 =
        (wordPos w.read (phaseOfRank w.P w.read t r j)).1%2 := by
      cases r
      · rw [lane_eq_false_iff] at hri hrj
        exact hri.trans hrj.symm
      · simp only [lane,decide_eq_true_eq] at hri hrj
        exact hri.trans hrj.symm
    simp only [event,balanced_eq]
    rw [he]
    omega

theorem clock_small {i : Nat} (hi : i < w.P) :
    Small (w.balanced i) := by
  have hx (n : Nat) :
      let lim := (n : Int) + (if (inDir w.read n).horizontal then 1 else 0);
      -lim ≤ 2*(wordPos w.read n).1 ∧ 2*(wordPos w.read n).1 ≤ lim := by
    induction n with
    | zero => exact ⟨Int.le_refl _, Int.le_refl _⟩
    | succ n ih =>
      have he : inDir w.read (n+1) = turn (w.read n) (inDir w.read n) := rfl
      have hm : wordPos w.read (n+1) = move (wordPos w.read n) (inDir w.read (n+1)) := rfl
      rw [hm, he]
      cases hd : inDir w.read n <;> cases hb : w.read n <;>
        simp [hd, turn, Direction.right, Direction.left, Direction.horizontal, move] at ih ⊢ <;>
        omega
  have hx' := hx i
  have hl := w.limit
  have hw := w.horizon.fits
  let a := (wordPos w.read i).1
  have ha : -74 ≤ a ∧ a ≤ 74 := by
    simp [a]; dsimp only at hx'; split at hx' <;> omega
  have hs : 0≤w.horizon.half := by unfold WideHorizon.half; omega
  have h₁ := Int.mul_le_mul_of_nonneg_left ha.1 hs
  have h₂ := Int.mul_le_mul_of_nonneg_left ha.2 hs
  change Small ((w.aliasTime i : Int) - w.horizon.half*a)
  unfold aliasTime Small WideHorizon.half at *
  split <;> omega

theorem successor {i : Nat} {d : Direction} (hi : i < w.P)
    (ho : outDir w.read i = d) (hk : Drift.succ w.P i ≠ w.cut) :
    w.balanced (Drift.succ w.P i) =
      w.balanced i + 1 - w.horizon.half * WideHorizon.dx d := by
  have he : (wordPos w.read (i+1)).1 = (wordPos w.read i).1 + WideHorizon.dx d := by
    change (move (wordPos w.read i) (outDir w.read i)).1 = _
    rw [ho]
    cases d <;> simp [move,WideHorizon.dx] <;> omega
  have lim := w.limit
  have cut := w.cut_lt
  by_cases h : i+1 < w.P
  · have hs : Drift.succ w.P i = i+1 := Nat.mod_eq_of_lt h
    rw [hs] at hk ⊢
    unfold balanced aliasTime
    rw [he, Int.mul_add]
    split <;> split <;> omega
  · have hp : i+1 = w.P := by omega
    have hs : Drift.succ w.P i = 0 := by
      change (i+1)%w.P = 0
      rw [hp, Nat.mod_self]
    rw [hs] at hk ⊢
    have ha : (wordPos w.read (i+1)).1 = 2 := by
      rw [hp, show wordPos w.read w.P = (2,-2) from w.drift]
    have hb : (wordPos w.read 0).1 = 0 := rfl
    unfold balanced aliasTime
    have ht := congrArg (fun u => w.horizon.half * u) (he.symm.trans ha)
    rw [Int.mul_add] at ht
    have hc : w.horizon.half*2 = w.horizon.ticks := by
      have := w.horizon.multiple
      unfold WideHorizon.half
      omega
    rw [hc] at ht
    rw [hb, Int.mul_zero]
    split <;> split <;> omega

end WideWord
end LangtonsAnt.RankPorts
