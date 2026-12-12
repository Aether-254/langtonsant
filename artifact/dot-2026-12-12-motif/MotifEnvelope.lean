import MotifTotals
import IncidenceEnvelope

/-!
# An all-depth traffic bound from the checked motif potential

Only odd layers can contribute positive net income, and then only by
one weighted unit per drift residue class. This is the alternating
stable-rank law, not a hypothesis on visited cells.
-/

namespace LangtonsAnt.S120.Motif
open Incidence DiagonalMultipleLanes TwoCellDiagonal

variable {P i j m : Nat} {w : Nat → Bool}

def slice (t : Bool) (w : Nat → Bool) (L : Int) (d i : Nat) : Int :=
  if level t w i = L then payment (fromBelow t w i) (upward t w i) d else 0

def straightColor (t : Bool) (L : Int) : Bool := decide (orient t L % 2 = 1)

theorem slice_eq (t : Bool) (w : Nat → Bool) (L : Int) (d i : Nat) :
    slice t w L d i = (weight d : Int) *
      ((hit (colored w (orient t L) (!(straightColor t L)) i) : Int) -
       (hit (colored w (orient t L) (straightColor t L) i) : Int)) := by
  unfold slice colored
  rw [← on_orient]
  by_cases hl : level t w i = L
  · have hh := inDir_horizontal_eq w i
    have he : layer (wordPos w i) = orient t L := of_decide_eq_true
      ((on_orient t w L i).symm.trans (decide_eq_true hl))
    rw [he] at hh
    rw [ite_eq_left hl, decide_eq_true hl, straightColor, ← hh]
    unfold payment fromBelow upward slope outDir
    cases t <;> cases inDir w i <;> cases w i <;>
      simp [orient, layerDelta, turn, Direction.left, Direction.right, Direction.horizontal, hit]
  · simp [hl, hit]

theorem slice_bound (t : Bool) (L : Int) (d : Nat) (h : ConsistentWord P w)
    (hm : 0 < m) (hd : wordDrift P w = diagDrift m) :
    total P (slice t w L d) ≤ (weight d : Int) * (if L%2 = 1 then (m : Int) else 0) := by
  have hv : layer (wordDrift P w) = 0 := by rw [hd, layer_diagDrift]
  have he := total_eq (P := P) (fun i _ => slice_eq t w L d i)
  rw [he, total_mul, total_sub, total_nat, total_nat, ← counted_tot, ← counted_tot]
  apply Int.mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
  rw [straightColor, orient_parity]
  split
  · rename_i hp
    rw [decide_eq_true hp]
    have hb := white_le_black_add_m h hm hd (orient t L)
    simp only [Bool.not_true]
    omega
  · rename_i hp
    rw [decide_eq_false hp]
    have hb := black_le_white h hv (orient t L)
    simp only [Bool.not_false]
    omega

theorem income_by_layer (t : Bool) (k : Nat) (hi : i < P) :
    income t w (start t P w + k) i = total (k+1)
      (fun j => slice t w (start t P w + j) (k-j) i) := by
  let a := (level t w i - start t P w).toNat
  have hx := start_min (w := w) t hi
  have ha : level t w i = start t P w + a := by dsimp [a]; omega
  have he (j : Nat) : slice t w (start t P w + j) (k-j) i =
      if a = j then payment (fromBelow t w i) (upward t w i) (k-a) else 0 := by
    unfold slice
    by_cases h : a = j
    · subst j; rw [ite_eq_left ha, ite_eq_left rfl]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  rw [total_eq (P := k+1) (fun j _ => he j), total_single, income]
  have hd : (start t P w + k - level t w i).toNat = k-a := by omega
  rw [hd]
  split <;> split <;> first | rfl | omega

def envelope (k : Nat) :=
  tot (k+1) (fun j => if j%2 = 0 then weight (k-j) else 0)

theorem flow_cap (t : Bool) (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) (k : Nat) :
    wallFlow t P w k ≤ envelope k * m := by
  have hv : layer (wordDrift P w) = 0 := by rw [hd, layer_diagDrift]
  have ho := start_odd t h hv
  have he := financed t (start t P w + k) h hv
  rw [start_add, total_eq (P := P) (fun _ hi => income_by_layer (w := w) t k hi)] at he
  let f := fun i (j : Nat) => slice t w (start t P w + j) (k-j) i
  change (wallFlow t P w k : Int) ≤ total P (fun i => total (k+1) (f i)) at he
  rw [total_swap] at he
  apply Int.ofNat_le.mp
  refine Int.le_trans he ?_
  rw [envelope, Nat.mul_comm, tot_mul, ← total_nat]
  apply total_le
  intro j _
  refine Int.le_trans (slice_bound t (start t P w + j) (k-j) h hm hd) ?_
  by_cases hj : j%2 = 0
  · have hh : (start t P w + j)%2 = 1 := by omega
    simp [hh, hj, Int.mul_comm]
  · have hh : (start t P w + j)%2 ≠ 1 := by omega
    simp [hh, hj]

end LangtonsAnt.S120.Motif
