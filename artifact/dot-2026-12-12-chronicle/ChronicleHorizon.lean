import ChronicleGate
import BandEscape

/-!
# Unconditional executable inversion and a least uniform horizon

Use zero-based discovery indices. D(i+1) observations (indices
0 through D(i+1)-1) suffice to determine discovery i on every
board. The direct power-of-two horizon is deliberately coarse;
minimumWait searches only inside that proved finite interval.
-/
namespace LangtonsAnt.Pigment.Chronicle
open Strata Ledger RangePower.Root.Cone.Bands
set_option maxHeartbeats 0
variable {x : Stream} {i k n : Nat}

def D : Nat → Nat
  | 0 => 0
  | i+1 => 2^((i+25)/4+1)

theorem log_size (a : Physical x) (n : Nat) : 4*n.log2≤size x n+25 := by
  obtain ⟨s,rfl⟩ := a
  rw [size_actual]
  exact log_range (s:=s) (n:=n) (A:=sites s n)
    (fun j l => mem_sites.mpr ⟨j,l,rfl⟩)

theorem covers (a : Physical x) (i : Nat) : i<size x (D (i+1)) := by
  have u := log_size a (D (i+1))
  rw [D,Nat.log2_two_pow] at u
  rw [D]
  omega

theorem enough : Horizon D := by
  intro k
  rw [←universal,ready_iff]
  intro x a
  cases k with
  | zero => exact Nat.zero_le _
  | succ i => exact covers a i

def minimumWait (k : Nat) := earliest (D k) k

theorem sharp : Recovers k n ↔ minimumWait k≤n := earliest_iff (enough _)

theorem optimum : Horizon minimumWait :=
  fun _ => sharp.mpr (Nat.le_refl _)

theorem interval (k : Nat) : k≤minimumWait k ∧ minimumWait k≤D k := by
  have b : Physical (readColor blank) := ⟨blank,rfl⟩
  have l := (recover_iff b).mp (optimum k _ b)
  rw [size_actual] at l
  exact ⟨Nat.le_trans l (pace _ _),earliest_le (enough _)⟩

theorem run_inverse : Homeomorphism Physical expand (decoder D) :=
  decoder_homeo enough

theorem sharp_inverse : Homeomorphism Physical expand (decoder minimumWait) :=
  decoder_homeo optimum

#print axioms log_size
#print axioms covers
#print axioms enough
#print axioms sharp
#print axioms optimum
#print axioms interval
#print axioms run_inverse
#print axioms sharp_inverse
end LangtonsAnt.Pigment.Chronicle
