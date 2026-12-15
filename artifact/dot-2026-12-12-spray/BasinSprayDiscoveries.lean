import BasinSprayQuotient
import BasinSurvey

/-!
# Measuring the black correction in the original trajectory

The filter is the starting coloring, not the changing board. Each
distinct queried site contributes at most once. On a translating
trajectory the count grows by exactly the number of dark rank-zero
representatives in every sufficiently late period.
-/
namespace LangtonsAnt.Basin.Spray
open Oblique.Clock Ripple.Fibre

def initiallyBlack (s : State) (n : Nat) :=
  (Survey.arrivals s s.board n).length

def blackTest (s : State) (n : Nat) := Survey.fresh s n && s.board (run s n).pos

variable {s : State} {T P K B n c : Nat} {v : Point}

theorem test (s : State) (n : Nat) :
    blackTest s n=true ↔ Fresh s n ∧ readColor s n=true := by
  rw [blackTest,Bool.and_eq_true,Survey.fresh_iff]
  constructor
  · exact fun ⟨h,ha⟩ => ⟨h,h.ink.trans ha⟩
  · rintro ⟨h,hr⟩
    exact ⟨h,(Ink.First.ink h).symm.trans hr⟩

theorem count_step (s : State) (n : Nat) :
    initiallyBlack s (n+1)=initiallyBlack s n+if blackTest s n then 1 else 0 :=
  Survey.advance _ _ _

theorem count_filter (s : State) (i d : Nat) (f : Nat → Bool)
    (h : ∀ j, j<d → blackTest s (i+j)=f j) :
    initiallyBlack s (i+d)=initiallyBlack s i+((List.range d).filter f).length := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [←Nat.add_assoc,count_step,h d (by omega),ih (fun j hj => h j (by omega)),
      List.range_succ,List.filter_append,List.length_append]
    cases h : f d <;> simp [h,Nat.add_assoc]

theorem late_block (h : HighwayFrom s T P v) (hp : 0<P)
    (hk : 2*P≤K) (hu : ∀ i, P*K≤i → (Fresh s (T+i) ↔ Fresh (run s T) i)) :
    initiallyBlack s (T+P*K+P)=initiallyBlack s (T+P*K)+
      (dark P (readColor (run s T))).length := by
  rw [dark,rankZeroReps,List.filter_filter]
  apply count_filter
  intro i hi
  apply Bool.eq_iff_iff.mpr
  rw [test,Nat.add_assoc,hu _ (by omega),block_fresh (onset h) hp hk hi,
    Bool.and_eq_true,decide_eq_true_eq]
  have he : readColor s (T+(P*K+i))=readColor (run s T) i := by
    rw [←rank_color (onset h) K i,readColor,run_add,readColor]
  rw [he,and_comm]

theorem black_growth (h : HighwayFrom s T P v) (hp : 0<P) :
    Grows (initiallyBlack s) P (dark P (readColor (run s T))).length := by
  obtain ⟨A,hA⟩ := first_seen s T
  obtain ⟨M,hM⟩ := ((occupied h hp).mpr rfl).beat
  let k := 2*P+A+M
  have hmul := Nat.le_mul_of_pos_left k hp
  have hk : 2*P≤k ∧ A≤k ∧ M≤k := by unfold k;omega
  have ht := late_block h hp hk.1 (fun i hi => hA i (by omega))
  let L := T+P*k
  refine ⟨L,?_⟩
  intro n hn
  obtain ⟨j,rfl⟩ : ∃ j,n=L+j := ⟨n-L,by omega⟩
  have hl : T≤L ∧ M≤L := by unfold L;omega
  clear hn
  induction j with
  | zero => exact ht
  | succ j ih =>
    have he : blackTest s (L+j+P)=blackTest s (L+j) := by
      apply Bool.eq_iff_iff.mpr
      rw [test,test,hM _ (by omega),h.reads_periodic (by omega)]
    rw [show L+j.succ+P=L+j+P+1 by omega,show L+j.succ=L+j+1 by omega,
      count_step,count_step,he,ih]
    omega

theorem drawn (s : State) (n : Nat) : Drawn s n (Survey.arrivals s s.board n) :=
  fun i hi h => Survey.arrivals_iff.mpr ⟨⟨i,hi,rfl⟩,h⟩

theorem all_points (s : State) (n : Nat) : Covers s n (Survey.arrivals s (fun _=>true) n) :=
  fun i hi => Survey.arrivals_iff.mpr ⟨⟨i,hi,rfl⟩,rfl⟩

theorem budget (s : State) (n : Nat) :
    6*((run s n).pos.1-s.pos.1-9).toNat≤volume s n+36*initiallyBlack s n := by
  rw [←reach_volume]
  exact footprint (all_points s n) (drawn s n)

theorem limit (h : HighwayFrom s T P v) (hp : 0<P)
    (hk : Grows (volume s) P K) (hc : Grows (initiallyBlack s) P c) :
    6*peak v≤K+4*min 9 (peak v)*c := by
  obtain ⟨A,hA⟩ := hc
  obtain ⟨B,hB⟩ := black_growth h hp
  have hh := hA (A+B) (by omega)
  rw [hB _ (by omega)] at hh
  rw [←Nat.add_left_cancel hh]
  exact floor h hp hk

end LangtonsAnt.Basin.Spray
