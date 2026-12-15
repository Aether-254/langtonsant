import RippleSpectrum
import RippleHarvest
import HighwayEntrance

/-!
# All clocks on the standard tail

The first-visit signal has exactly 22 ones per 104 steps. This rules
out every shorter period except possibly 52. A single incompatible
pair of positions in the checked timetable rules out that half-period.
-/
namespace LangtonsAnt.Ripple.Fibre

variable {a : State} {P K : Nat}

theorem hits_iff (n i j : Nat) :
    j∈Garden.arrivals n i ↔ i≤j ∧ j<i+n ∧ Garden.novel j=true := by
  induction n generalizing i with
  | zero => simp [Garden.arrivals];omega
  | succ n ih =>
    rw [Garden.arrivals]
    split
    · rename_i h
      rw [List.mem_cons,ih]
      by_cases he : i=j
      · subst j;simp [h]
      · by_cases ht : Garden.novel j=true <;> simp [ht] <;> omega
    · rename_i h
      rw [ih]
      by_cases he : i=j
      · subst j;simp [h]
      · by_cases ht : Garden.novel j=true <;> simp [ht] <;> omega

theorem hits (j : Nat) (h₁ : 86≤j) (h₂ : j<190) :
    Fresh Garden.stem j ↔ j∈Garden.timetable := by
  rw [← Garden.table_ok,hits_iff,and_iff_right h₁,and_iff_right h₂]
  exact (Garden.novel_iff j).symm

theorem repeats (i : Nat) (hi : 86≤i) (k : Nat) :
    Fresh Garden.stem (i+104*k) ↔ Fresh Garden.stem i := by
  change (∀ j, j<i+104*k → _) ↔ ∀ j, j<i → _
  rw [←Garden.novel_iff,←Garden.novel_iff]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,Garden.novel_period (by omega)]
    exact ih

theorem whole : Grows (volume Garden.stem) 104 22 := by
  refine ⟨86,?_⟩
  intro n hn
  obtain ⟨t,rfl⟩ : ∃ t,n=86+t := ⟨n-86,by omega⟩
  exact Garden.growth t

theorem period_multiple (h : Grows (volume Garden.stem) P K) :
    P=104*(P/104) ∧ K=22*(P/104) := by
  have he := whole.rate h
  by_cases hz : P=52+104*(P/104)
  · obtain ⟨T,hT⟩ := h.beat
    have fresh : Fresh Garden.stem 86 := (hits 86 (by decide) (by decide)).mpr (by decide)
    have stale : ¬Fresh Garden.stem 138 := mt (hits 138 (by decide) (by decide)).mp (by decide)
    have hi := (hT (86+104*T) (by omega)).mpr ((repeats 86 (by omega) T).mpr fresh)
    rw [show 86+104*T+P=138+104*(T+P/104) by omega] at hi
    exact False.elim (stale ((repeats 138 (by omega) _).mp hi))
  · omega

theorem standard_tail (h : EventuallyStandard a) :
    ∃ U, readColor (run a U)=readColor Garden.stem := by
  obtain ⟨T,_,_,_,hh⟩ := h
  refine ⟨T+8,?_⟩
  funext i
  rw [Garden.stem_read,←standardColor_eq_certifiedColor,←hh]
  unfold readColor
  rw [←run_add,Nat.add_assoc]

theorem standard_volume (h : EventuallyStandard a) :
    Grows (volume a) P K ↔ ∃ k, P=104*k ∧ K=22*k := by
  obtain ⟨U,hU⟩ := standard_tail h
  have he : readColor (run a U)=readColor (run Garden.stem 0) := hU
  rw [tail_invariant he]
  exact ⟨fun hp => ⟨_,period_multiple hp⟩,
    by rintro ⟨k,rfl,rfl⟩;exact whole.multiply k⟩

theorem standard_first_visit (h : EventuallyStandard a) :
    Beat a P ↔ 104∣P := by
  rw [beat_iff]
  constructor
  · rintro ⟨K,hK⟩
    obtain ⟨k,hp,_⟩ := (standard_volume h).mp hK
    exact ⟨k,hp⟩
  · rintro ⟨k,rfl⟩
    exact ⟨22*k,(standard_volume h).mpr ⟨k,rfl,rfl⟩⟩

theorem standard_clock (hf : FiniteSupport a.board) (h : EventuallyStandard a) :
    Clock a P K ↔ ∃ k, P=104*k ∧ K=22*k :=
  (observed hf).trans (standard_volume h)

theorem standard_deadlines (hf : FiniteSupport a.board) (h : EventuallyStandard a) :
    ∃ M, ∀ m, M≤m → ∃ N, ∀ k, Threshold a (m+22*k) (N+104*k) :=
  orbit hf ((inverse hf).mp ((standard_clock hf h).mpr ⟨1,rfl,rfl⟩))

end LangtonsAnt.Ripple.Fibre
