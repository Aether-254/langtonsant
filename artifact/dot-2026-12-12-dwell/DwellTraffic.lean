import DwellLayer

/-! Flux through a single cut of an arbitrary finite segment. -/

namespace LangtonsAnt.S120.Dwell
open Incidence

variable {s : State} {N R : Nat}

def slice (t : Bool) (L : Int) (d : Nat) (s : State) : Int :=
  if z t s = L then Motif.payment (Motif.sign t s.dir) (up t s) d else 0

theorem slice_eq (t : Bool) (L : Int) (d : Nat) (s : State) :
    slice t L d s = Motif.weight d * layerGain t L s := by
  by_cases hz : z t s = L
  · rw [slice, layerGain, ite_eq_left hz, ite_eq_left hz, gain, Motif.payment]
    split <;> simp
  · simp [slice, layerGain, hz]

theorem slice_bound (t : Bool) (L : Int) (d : Nat) (h : Covers s N R) :
    Motif.total N (fun i => slice t L d (run s i)) ≤ ↑(R * Motif.weight d) := by
  rw [Motif.total_eq (fun i _ => slice_eq t L d (run s i)), Motif.total_mul,
    Nat.mul_comm, Int.natCast_mul]
  exact Int.mul_le_mul_of_nonneg_left (layer_bound t L h) (Int.natCast_nonneg _)

theorem income_by_layer (t : Bool) (B : Int) (k : Nat) (s : State) (hb : B ≤ z t s) :
    income t (B + k) s = Motif.total (k+1)
      (fun j => slice t (B + j) (k-j) s) := by
  let a := (z t s - B).toNat
  have ha : z t s = B + a := by dsimp [a]; omega
  have he (j : Nat) : slice t (B + j) (k-j) s =
      if a = j then Motif.payment (Motif.sign t s.dir) (up t s) (k-a) else 0 := by
    unfold slice
    by_cases h : a = j
    · subst j; rw [ite_eq_left ha, ite_eq_left rfl]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  rw [Motif.total_eq (P := k+1) (fun j _ => he j), Motif.total_single, income]
  have hd : (B + k - z t s).toNat = k-a := by omega
  rw [hd]
  split <;> split <;> first | rfl | omega

theorem income_bound (t : Bool) (B : Int) (k : Nat)
    (hb : ∀ i, i < N → B ≤ z t (run s i)) (h : Covers s N R) :
    Motif.total N (fun i => income t (B + k) (run s i)) ≤ ↑(R * allWeights k) := by
  rw [Motif.total_eq (fun i hi => income_by_layer t B k (run s i) (hb i hi))]
  let f := fun i (j : Nat) => slice t (B + j) (k-j) (run s i)
  change Motif.total N (fun i => Motif.total (k+1) (f i)) ≤ _
  rw [Motif.total_swap, allWeights, tot_mul, ← Motif.total_nat]
  exact Motif.total_le fun j _ => slice_bound t (B + j) (k-j) h

theorem traffic_incomes (t : Bool) (B : Int) (k : Nat)
    (hb : ∀ i, i ≤ N → B ≤ z t (run s i)) :
    traffic t (B+k) s N + 2 ≤
      Motif.total N (fun i => income t (B+k) (run s i)) + 6 * (Motif.weight k : Int) := by
  have ha := financed t (B+k) s N
  have h0 := account_bound t B s k (hb 0 (by omega))
  have hn := account_bound t B (run s N) k (hb N (by omega))
  omega

/-- The two endpoint accounts together cost at most 6·a(k)−2.
No projected layer above the starting wall is assumed unreachable. -/
theorem traffic_exact_bound (t : Bool) (B : Int) (k : Nat)
    (hb : ∀ i, i ≤ N → B ≤ z t (run s i)) (h : Covers s N R) :
    traffic t (B+k) s N + 2 ≤ ↑(R * allWeights k + 6 * Motif.weight k) := by
  have ha := traffic_incomes t B k hb
  have hi := income_bound t B k (fun i hi => hb i (by omega)) h
  omega

theorem traffic_bound (t : Bool) (B : Int) (k : Nat)
    (hb : ∀ i, i ≤ N → B ≤ z t (run s i)) (h : Covers s N R) :
    traffic t (B+k) s N + 2 ≤ ↑((2*R+6) * Motif.envelope k) := by
  refine Int.le_trans (traffic_exact_bound t B k hb h) (Int.ofNat_le.mpr ?_)
  have ha := Nat.mul_le_mul_left R (allWeights_le k)
  rw [← Nat.mul_assoc, Nat.mul_comm R 2] at ha
  rw [Nat.add_mul]
  exact Nat.add_le_add ha (Nat.mul_le_mul_left _ (weight_le k))

end LangtonsAnt.S120.Dwell
