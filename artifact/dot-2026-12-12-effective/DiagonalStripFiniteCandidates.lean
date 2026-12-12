import DiagonalStripEffectiveDrift
import DiagonalColumnPeriodBound
import PeriodicWord

/-! Fixed-width strips admit an explicit finite over-approximation of the
possible periodic read words. This is not a proof of strip capture. -/

namespace LangtonsAnt.DiagonalStrip

private theorem map_const_sum (A : List Int) (c : Nat) :
    (A.map (fun _ => c)).sum = A.length * c := by
  induction A with
  | nil => simp
  | cons a as ih => simp [ih, Nat.succ_mul, Nat.add_comm]

/-- Number of entry sequences of length at most `k` over `a` heights. -/
def signatureCount (a : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => 1 + a * signatureCount a k

theorem words_length_signatureCount (A : List Int) (k : Nat) :
    (EastExcursionReplay.words A k).length = signatureCount A.length k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [EastExcursionReplay.words, List.length_cons, List.length_flatMap,
      List.length_map, map_const_sum, ih, signatureCount, Nat.add_comm]

theorem driftLimit_eq (W : Nat) :
    driftLimit W = signatureCount (W+1) (twoWallEntryBound W) := by
  simp [driftLimit, words_length_signatureCount]

def periodLimit (W : Nat) : Nat := driftLimit W * twoWallColumnVisitBound W

private theorem toNat_eq_abs {a : Int} (ha : 0 ≤ a) : a.toNat = a.natAbs := by
  apply Int.ofNat_inj.mp
  rw [Int.toNat_of_nonneg ha, Int.natAbs_of_nonneg ha]

theorem period_le_of_either_tail {s : State} {p t : Nat} {m : Int}
    (B : Int) (W S : Nat) (hm : m ≠ 0) (h : HighwayFrom s t p (m,-m))
    (hs : ∀ n, S ≤ n → B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+W) :
    p ≤ m.natAbs * twoWallColumnVisitBound W := by
  by_cases hp : 0 < m
  · simpa only [toNat_eq_abs (by omega : 0 ≤ m)] using highway_period_le_of_tail_two_walls B W S hp h hs
  · have hp' : 0 < -m := by omega
    have hr := h.rotate .south
    change HighwayFrom (rotateState .south s) t p (-m,-(-m)) at hr
    have hb := highway_period_le_of_tail_two_walls (-B-W) W S hp' hr (by
      intro n hn
      rw [rotate_run]
      obtain ⟨hlo,hhi⟩ := hs n hn
      change -B-(W:Int) ≤ -(run s n).pos.1 + -(run s n).pos.2 ∧
        -(run s n).pos.1 + -(run s n).pos.2 ≤ -B-(W:Int)+(W:Int)
      unfold weight at hlo hhi
      omega)
    simpa only [toNat_eq_abs (by omega : 0 ≤ -m), Int.natAbs_neg] using hb

theorem eventual_strip_effective_bounds (s : State) (B : Int) (W S : Nat)
    (hf : FiniteSupport s.board)
    (hs : ∀ n, S ≤ n → B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+W) :
    ∃ t p : Nat, ∃ m : Int, 0 < p ∧ m ≠ 0 ∧ m.natAbs ≤ driftLimit W ∧ p ≤ periodLimit W ∧
      HighwayFrom s t p (m,-m) ∧ ∀ j, readColor s (t+j+p) = readColor s (t+j) := by
  obtain ⟨t,p,m,hp,hm,hm',hh,hr⟩ := eventual_strip_bounded_drift s B W S hf hs
  exact ⟨t,p,m,hp,hm,hm',Nat.le_trans (period_le_of_either_tail B W S hm hh hs)
    (Nat.mul_le_mul_right _ hm'),hh,hr⟩

def binaryWords : Nat → List (List Bool)
  | 0 => [[]]
  | k+1 => [] :: ((binaryWords k).map (false :: ·) ++ (binaryWords k).map (true :: ·))

theorem mem_binaryWords_of_length {k : Nat} {w : List Bool} (h : w.length ≤ k) :
    w ∈ binaryWords k := by
  induction k generalizing w with
  | zero => have h' : w = [] := List.eq_nil_of_length_eq_zero (by omega)
            simp [h',binaryWords]
  | succ k ih =>
    cases w with
    | nil => simp [binaryWords]
    | cons a w =>
      have hm := ih (w := w) (by simpa using h)
      apply List.mem_cons_of_mem
      cases a
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨w,hm,rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨w,hm,rfl⟩)

def cyclicBits (bits : List Bool) (i : Nat) : Bool := (bits[i % bits.length]?).getD false

def candidates (W : Nat) : List (List Bool) :=
  (binaryWords (periodLimit W)).filter (fun bits =>
    decide (0 < bits.length) && checkConsistentWord bits.length (cyclicBits bits))

private theorem read_phase_mod {s : State} {t p : Nat} (hp : 0 < p)
    (hr : ∀ j, readColor s (t+j+p) = readColor s (t+j)) (i : Nat) :
    readColor s (t+i) = readColor s (t+i%p) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hi : i < p
    · rw [Nat.mod_eq_of_lt hi]
    · have hh := hr (i-p)
      rw [show t+(i-p)+p=t+i by omega, ih (i-p) (by omega)] at hh
      have hm : i%p = (i-p)%p := by
        calc
          _ = ((i-p)+p)%p := by rw [Nat.sub_add_cancel (by omega : p ≤ i)]
          _ = _ := Nat.add_mod_right _ _
      simpa only [hm] using hh

/-- The candidate list covers all finite-support width-W strip tails;
membership alone does not assert a particular source orbit or strip. -/
theorem eventual_strip_finite_word (s : State) (B : Int) (W S : Nat)
    (hf : FiniteSupport s.board)
    (hs : ∀ n, S ≤ n → B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+W) :
    ∃ t : Nat, ∃ m : Int, ∃ bits : List Bool, bits ∈ candidates W ∧
      m ≠ 0 ∧ m.natAbs ≤ driftLimit W ∧ HighwayFrom s t bits.length (m,-m) ∧
      ∀ j, readColor s (t+j) = cyclicBits bits j := by
  obtain ⟨t,p,m,hp,hm,hm',hlimit,hh,hr⟩ := eventual_strip_effective_bounds s B W S hf hs
  let b := (List.range p).map (fun i => readColor s (t+i))
  have hb : b.length = p := by simp [b]
  have hbRead (j : Nat) : cyclicBits b j = readColor s (t+j) := by
    unfold cyclicBits
    rw [hb]
    change (((List.range p).map (fun i => readColor s (t+i)))[j%p]?).getD false = _
    rw [List.getElem?_map, List.getElem?_range (Nat.mod_lt j hp)]
    exact (read_phase_mod hp hr j).symm
  have hc : ConsistentWord p (cyclicBits b) := by
    rw [show cyclicBits b = fun i => readColor s (t+i) by funext i; exact hbRead i]
    exact periodic_tail_consistent_at_start hf hp hh
  refine ⟨t,m,b,?_,hm,hm',by simpa only [hb] using hh,fun j => (hbRead j).symm⟩
  apply List.mem_filter.mpr
  refine ⟨mem_binaryWords_of_length (by simpa only [hb] using hlimit),?_⟩
  simp only [hb, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hp,(checkConsistentWord_iff p (cyclicBits b)).2 hc⟩

theorem span_ten_drift_explicit : driftLimit 10 = signatureCount 11 2178 := by
  rw [driftLimit_eq, twoWallEntryBound_ten]

theorem span_ten_period_explicit : periodLimit 10 = signatureCount 11 2178 * 6813 := by
  rw [periodLimit, span_ten_drift_explicit, twoWallColumnVisitBound_ten]

#print axioms span_ten_period_explicit
#print axioms driftLimit_eq
#print axioms eventual_strip_effective_bounds
#print axioms eventual_strip_finite_word
end LangtonsAnt.DiagonalStrip
