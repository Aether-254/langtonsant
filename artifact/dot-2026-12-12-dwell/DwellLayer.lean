import DwellLedger

/-! Layerwise net income is bounded by the number of credit losses. -/

namespace LangtonsAnt.S120.Dwell
open Incidence

theorem total_const (n : Nat) (v : Int) : Motif.total n (fun _ => v) = n * v := by
  induction n with
  | zero => simp [Motif.total]
  | succ n ih => rw [Motif.total, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

def layerGain (t : Bool) (L : Int) (s : State) : Int :=
  if z t s = L then gain t s else 0

theorem layer_bound {s : State} {N R : Nat} (t : Bool) (L : Int) (h : Covers s N R) :
    Motif.total N (fun i => layerGain t L (run s i)) ≤ R := by
  obtain ⟨g, hg⟩ := h (orient t L)
  let cs := (List.range R).map (fun j => (g j, orient t L - g j))
  let f := fun p : Point => if orient t (weight p) = L then 1 else 0
  have hb (i : Nat) (_ : i < N) : f (run s i).pos ≤ 1 := by unfold f; split <;> omega
  have hc (p : Point) (hp : 0 < f p) (ha : gained s N p) : p ∈ cs := by
    have hw : weight p = orient t L := by
      unfold f at hp
      split at hp
      · rename_i he; cases t <;> simp [orient] at he ⊢ <;> omega
      · omega
    obtain ⟨j, hj, he⟩ := hg p hw ha
    apply List.mem_map.mpr
    exact ⟨j, List.mem_range.mpr hj, Prod.ext he.symm (by dsimp; unfold weight at hw; omega)⟩
  have he (i : Nat) : layerGain t L (run s i) =
      (f (run s i).pos : Int) * gain t (run s i) := by
    unfold f layerGain z
    split <;> simp
  rw [Motif.total_eq (fun i _ => he i)]
  simpa [cs] using spatial_bound t f s N 1 hb cs hc

end LangtonsAnt.S120.Dwell
