import DwellTraffic

/-! From inward cut traffic to path length. Each inward step decreases
the distance to a chosen centre by one; every other step increases it
by one. No periodic alignment at the endpoints is required. -/

namespace LangtonsAnt.S120.Dwell
open Incidence

def toward (t : Bool) (C : Int) (s : State) : Int :=
  if z t s < C ∧ up t s then 1 else 0

theorem toward_eq (t : Bool) (B : Int) (q : Nat) (s : State) (hb : B ≤ z t s) :
    toward t (B+q) s = Motif.total q (fun k => cross t (B+k) s) := by
  let a := (z t s - B).toNat
  have ha : z t s = B + a := by unfold a; omega
  have he (j : Nat) : cross t (B+j) s =
      if a = j then (if up t s then 1 else 0) else 0 := by
    have hx : z t s = B+j ↔ a = j := by omega
    by_cases h : a = j <;> simp [cross, hx, h]
  rw [Motif.total_eq (fun j _ => he j), Motif.total_single, toward]
  have hx : z t s < B+q ↔ a < q := by omega
  by_cases h : a < q <;> simp [hx, h]

def inward (t : Bool) (C : Int) (s : State) (N : Nat) : Int :=
  Motif.total N (fun i => toward t C (run s i))

theorem inward_eq {s : State} {N : Nat} (t : Bool) (B : Int) (q : Nat)
    (hb : ∀ i, i < N → B ≤ z t (run s i)) :
    inward t (B+q) s N = Motif.total q (fun k => traffic t (B+k) s N) := by
  rw [inward, Motif.total_eq (fun i hi => toward_eq t B q (run s i) (hb i hi))]
  exact Motif.total_swap N q (fun i k => cross t (B+k) (run s i))

def bill (R k : Nat) := R * allWeights k + 6 * Motif.weight k

theorem inward_bound {s : State} {N R : Nat} (t : Bool) (B : Int) (q : Nat)
    (hb : ∀ i, i ≤ N → B ≤ z t (run s i)) (h : Covers s N R) :
    inward t (B+q) s N + q * 2 ≤ ↑(tot q (bill R)) := by
  rw [inward_eq t B q (fun i hi => hb i (by omega)), ← total_const,
    ← Motif.total_add, ← Motif.total_nat]
  exact Motif.total_le fun k _ => traffic_exact_bound t B k hb h

def distance (C : Int) (s : State) :=
  if weight s.pos < C then C - weight s.pos else weight s.pos - C

theorem up_rev (s : State) : up true s = !up false s := by
  unfold up
  cases (step s).dir <;> rfl

theorem distance_step (C : Int) (s : State) :
    distance C (step s) + 2 * (toward false C s + toward true (-C) s) = distance C s + 1 := by
  have he : weight (step s).pos = weight s.pos + (if up false s then 1 else -1) :=
    up_level false s
  unfold distance toward z
  rw [up_rev, he]
  cases up false s <;> simp [orient] <;> split <;> split <;> first | omega | split <;> omega

theorem distance_run (C : Int) (s : State) (N : Nat) :
    distance C (run s N) + 2 * (inward false C s N + inward true (-C) s N) =
      distance C s + N := by
  unfold inward
  induction N with
  | zero => simp [Motif.total]
  | succ N ih =>
    have he := distance_step C (run s N)
    rw [run_succ, Motif.total, Motif.total]
    omega

/-- Exact finite-segment estimate. Only the distance of the last state
from the centre matters on the right; an off-centre start is a rebate. -/
theorem segment_bound {s : State} {N R q : Nat} {B : Int}
    (hs : ∀ i, i ≤ N → B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B + 2 * q)
    (h : Covers s N R) :
    N + 7*q ≤ 4 * tot q (bill R) := by
  have h₀ := inward_bound false B q (s := s) (N := N) (fun i hi => (hs i hi).1) h
  have h₁ := inward_bound true (-(B + 2*q)) q (s := s) (N := N)
    (fun i hi => by
      have hh := (hs i hi).2
      change _ ≤ -weight (run s i).pos
      omega) h
  rw [show -(B + 2*(q : Int)) + q = -(B + q) by omega] at h₁
  have hd := distance_run (B+q) s N
  have hn := hs N (by omega)
  unfold distance at hd
  split at hd <;> split at hd <;> omega

end LangtonsAnt.S120.Dwell
