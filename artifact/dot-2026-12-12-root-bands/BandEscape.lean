import BandRate
import PhaseMass

/-!
# Consequences for the number of distinct sites and the time outside

A cap on consecutive queries entirely inside a set gives a temporal
escape bound by restarting after each exterior query. This is cheaper
than putting the exterior time count into each individual rim cap.
-/

namespace LangtonsAnt.RangePower.Root.Cone.Bands
open Patch (Guard)
open Phase (inside outside complement)
open Mouth.Pocket.Ten (rangeSize trace)
open Picket.Time (Covers seen_cover)
noncomputable section

def horizon (m : Nat) := min (m+bill m) (scale m*2^((m-1)/4))

variable {A : List Point} {s : State} {n K m : Nat}

theorem zero_guard (ha : Covers s n A) :
    Guard s n A 0 ∧ inside A s n=n := by
  have ho : outside A s n=0 := Picket.Time.empty (fun i hi h => h (ha i hi))
  have hc := complement A s n
  refine ⟨?_,by omega⟩
  intro q hq
  rw [visits,Mouth.visits_eq]
  exact Nat.le_of_eq (Picket.Time.empty (fun i hi he => hq.1 (he ▸ ha i hi)))

theorem duration (ha : Covers s n A) : n ≤ horizon A.length := by
  obtain ⟨hg,hi⟩ := zero_guard ha
  have hb := whole hg
  have hu := uniform hg
  change Mouth.tally (fun p => p∈A) s n = n at hi
  rw [hi] at hb hu
  simp only [cap,Nat.mul_zero,Nat.zero_add,Nat.one_mul] at hb hu
  exact Nat.le_min.mpr ⟨hb,hu⟩

theorem log_range (ha : Covers s n A) : 4*n.log2 ≤ A.length+25 := by
  by_cases hn : n=0
  · simp [hn]
  have hp : 0<A.length := List.length_pos_of_mem (ha 0 (by omega))
  exact bits hp (Nat.le_min.mp (duration ha)).2

theorem distinct (s : State) (n : Nat) :
    n ≤ horizon (rangeSize s n) ∧ 4*n.log2 ≤ rangeSize s n + 25 := by
  have ha := seen_cover s n
  exact ⟨duration ha,log_range ha⟩

theorem cover_window (s : State) (t n : Nat) (A : List Point)
    (ha : ∀ i, i<n → (run s (t+i)).pos∈A) :
    n ≤ horizon A.length ∧ 4*n.log2 ≤ A.length+25 := by
  have hc : Covers (run s t) n A := by
    intro i hi
    have := ha i hi
    rw [run_add] at this
    exact this
  exact ⟨duration hc,log_range hc⟩

theorem blocks (hb : ∀ t k, Covers t k A → k ≤ m) (s : State) (n : Nat) :
    n+1 ≤ (m+1)*(outside A s n+1) := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases hn : n≤m
    · exact Nat.le_trans (by omega : n+1≤m+1)
        (Nat.le_mul_of_pos_right _ (by omega))
    have he : ∃ k, k<m+1 ∧ (run s k).pos∉A := by
      apply Classical.byContradiction
      intro hf
      have hcov : Covers s (m+1) A := fun i hi =>
        Classical.byContradiction (fun hu => hf ⟨i,hi,hu⟩)
      have := hb s (m+1) hcov
      omega
    obtain ⟨k,hk,ho⟩ := he
    let j := n-(k+1)
    have hh := ih j (by unfold j;omega) (run s (k+1))
    have hl : outside A (run s (k+1)) j + 1 ≤ outside A s n := by
      unfold outside
      conv => rhs;rw [show n=k+1+j by unfold j;omega,Picket.Mesh.tally_add,Mouth.tally_end,
        ite_eq_left ho]
      omega
    have hu := Nat.mul_le_mul_left (m+1) hl
    rw [Nat.mul_succ (m+1) (outside A s n)]
    unfold j at *
    omega

theorem escape (A : List Point) (s : State) (n : Nat) :
    n+1 ≤ (horizon A.length+1)*(outside A s n+1) :=
  blocks (fun _ _ => duration) s n

theorem escape_le (A : List Point) (s : State) (n : Nat) (hm : A.length≤m) :
    n+1 ≤ (horizon m+1)*(outside A s n+1) := by
  let L := A ++ List.replicate (m-A.length) (0,0)
  have hl : L.length=m := by simp [L];omega
  have he := escape L s n
  rw [hl] at he
  have ht : outside L s n ≤ outside A s n :=
    Mouth.tally_mono (fun _ hq hp => hq (List.mem_append.mpr (Or.inl hp))) s n
  exact Nat.le_trans he (Nat.mul_le_mul_left _ (by omega))

theorem floor (A : List Point) (s : State) (n : Nat) (hm : A.length≤m) :
    n/(horizon m+1) ≤ outside A s n := by
  have hh := escape_le A s n hm
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (show 0<horizon m+1 by omega)).mpr
  rw [Nat.mul_comm]
  exact hh

theorem twenty (A : List Point) (s : State) (n : Nat) (hm : A.length≤20) :
    n ≤ 1813*outside A s n + 1812 := by
  have hh := escape_le A s n hm
  rw [show horizon 20=1812 by decide] at hh
  omega

end
end LangtonsAnt.RangePower.Root.Cone.Bands
