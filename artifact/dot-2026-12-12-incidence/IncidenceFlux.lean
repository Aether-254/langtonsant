import IncidenceCharge
import S122ExtremalLedger

/-!
# Incidence and cut flow

The excess of apices over valleys through any level is exactly its
inward flux. Summing the two local ports of each valley gives a separate
four-unit debit in the usual threefold layer propagation bound.
-/

namespace LangtonsAnt.S120.Incidence
open DiagonalMultipleLanes TwoCellDiagonal

variable {P i j m : Nat} {w : Nat → Bool} {t r : Bool} {L : Int}

def upward (t : Bool) (w : Nat → Bool) (i : Nat) := decide (slope true t w i = 1)
def fromBelow (t : Bool) (w : Nat → Bool) (i : Nat) := decide (slope false t w i = -1)

theorem through_succ (P : Nat) (t : Bool) (w : Nat → Bool) (L : Int) (f : Nat → Bool) :
    counted P (through t w (L+1) f) = counted P (through t w L f) +
      counted P (here t w (L+1) f) := by
  rw [counted_tot, counted_tot, counted_tot, tot_add]
  apply tot_eq
  intro i _
  unfold through here
  cases f i
  · rfl
  · by_cases a : level t w i ≤ L
    · have b : level t w i ≤ L+1 := by omega
      have c : level t w i ≠ L+1 := by omega
      simp [hit, a, b, c]
    · have b : level t w i ≤ L+1 ↔ level t w i = L+1 := by omega
      simp [hit, a, b]

theorem through_step (t : Bool) (L : Int) (h : ConsistentWord P w)
    (hv : layer (wordDrift P w) = 0) :
    counted P (through t w (L+1) (fromBelow t w)) =
    counted P (through t w L (upward t w)) := by
  rw [← counted_ray true P (through t w (L+1) (fromBelow t w)), counted_tot, counted_tot]
  apply tot_eq
  intro i hi
  unfold through fromBelow upward
  have hs := slope_ray true t h hi
  change slope false t w (ray true P i) = -slope true t w i at hs
  rw [level_ray true t h hv hi, hs]
  by_cases he : slope true t w i = 1
  · simp [he]
  · have hn : -slope true t w i ≠ -1 := by omega
    simp [he, hn]

theorem through_balance (t : Bool) (P : Nat) (w : Nat → Bool) (L : Int) :
    counted P (peaks t w L) + counted P (through t w L (fromBelow t w)) =
    counted P (dips t w L) + counted P (through t w L (upward t w)) := by
  simp only [counted_tot, tot_add]
  apply tot_eq
  intro i _
  unfold peaks dips through
  cases decide (level t w i ≤ L)
  · simp [hit]
  · unfold apex valley fromBelow upward bend slope
    cases t <;> cases inDir w i <;> cases outDir w i <;> rfl

theorem on_orient (t : Bool) (w : Nat → Bool) (L : Int) (i : Nat) :
    decide (level t w i = L) = onLayer w (orient t L) i := by
  apply Bool.eq_iff_iff.mpr
  cases t <;> simp [level, onLayer, orient] <;> omega

theorem here_upward (t : Bool) (w : Nat → Bool) (L : Int) :
    here t w L (upward t w) = leave (sgn t) w (orient t L) := by
  funext i
  rw [here, on_orient, leave, Bool.and_comm]
  unfold upward slope
  cases t <;> cases outDir w i <;> rfl

/-- A cyclic conservation identity, with no boundary correction at the seam. -/
theorem apex_balance (t : Bool) (L : Int) (h : ConsistentWord P w)
    (hv : layer (wordDrift P w) = 0) :
    counted P (peaks t w L) = counted P (dips t w L) + flow t P w (orient t L) := by
  have ha := through_balance t P w L
  have hb := through_step t (L-1) h hv
  have hc := through_succ P t w (L-1) (upward t w)
  rw [show L-1+1 = L by omega] at hb hc
  rw [here_upward] at hc
  unfold flow
  omega

theorem incidence_flux (t : Bool) (L : Int) (h : ConsistentWord P w)
    (hv : layer (wordDrift P w) = 0) :
    flow t P w (orient t L) ≤ counted P (dips t w L) +
      2 * counted P (dip t w (L+1)) + counted P (dip t w (L+2)) := by
  have ha := incidence t L h hv
  rw [apex_balance t L h hv] at ha
  have hd : counted P (dips t w (L+1)) = counted P (dips t w L) +
      counted P (dip t w (L+1)) := through_succ P t w L _
  omega

/-- A non-bending visit uses one outward port; a valley uses both. -/
theorem outer_ports_exact (t : Bool) (P : Nat) (w : Nat → Bool) (L : Int) :
    2 * counted P (dip t w L) + counted P (colored w (orient t L) (decide (orient t L % 2 = 1))) =
      counted P (arrive (sgn t) w (orient t L)) + counted P (leave (-sgn t) w (orient t L)) := by
  simp only [counted_tot, tot_mul, tot_add]
  apply tot_eq
  intro i _
  rw [dip, here, on_orient, colored, arrive, leave]
  cases ho : onLayer w (orient t L) i
  · simp [hit]
  · have ha := inDir_horizontal_eq w i
    rw [show layer (wordPos w i) = orient t L from of_decide_eq_true ho] at ha
    rw [← ha]
    unfold valley bend slope outDir
    cases t <;> cases inDir w i <;> cases w i <;> rfl

theorem orient_step (t : Bool) (L : Int) : orient t (L+1) = orient t L + sgn t := by
  cases t <;> simp [orient, sgn] <;> omega

theorem orient_parity (t : Bool) (L : Int) : orient t L % 2 = L % 2 := by
  cases t <;> simp [orient] <;> omega

/-- Pressure from the alternating stable ranks, including every valley debit. -/
theorem pressure (t : Bool) (L : Int) (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) :
    flow t P w (orient t (L+1)) + 4 * counted P (dip t w (L+1)) ≤
      3 * flow t P w (orient t L) + (if (L+1)%2 = 1 then m else 0) := by
  have hv : layer (wordDrift P w) = 0 := by rw [hd, layer_diagDrift]
  have hp := flow_outer t h hv (orient t L)
  rw [← orient_step t L] at hp
  have hc := split_color P w (orient t (L+1))
  have ho := split_departures t P w (orient t (L+1))
  have hb := outer_ports_exact t P w (L+1)
  rw [orient_parity] at hb
  unfold flow at hp ⊢
  split
  · rename_i he
    rw [decide_eq_true he] at hb
    have hu := white_le_black_add_m h hm hd (orient t (L+1))
    omega
  · rename_i he
    rw [decide_eq_false he] at hb
    have hu := black_le_white h hv (orient t (L+1))
    omega

end LangtonsAnt.S120.Incidence
