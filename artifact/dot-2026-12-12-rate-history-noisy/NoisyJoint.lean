import NoisyChoice

/-!
# Joint scaling for arbitrary positive periodic targets
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

open Wheel Cost

variable {s : State} {v : Point} {w u : Nat → Bool} {T P q : Nat}

theorem amplify (hh : HighwayFrom s T P v) (k : Nat) :
    HighwayFrom s T (P*k) (scalePoint v k) := by
  intro n hn
  induction k with
  | zero => simp [scalePoint]
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    obtain ⟨hp,hd⟩ := hh (n+P*k) (by omega)
    rw [hp,hd,ih.1,ih.2]
    simp [scalePoint,Int.add_mul,Int.add_assoc]

theorem target_mul (hw : Cycle w q) (P : Nat) : Cycle w (P*q) := by
  rw [Nat.mul_comm]
  exact fun i => hw.mul i P

theorem missing_mul (hu : Cycle u P) (v : Point) (k : Nat) :
    mass (scalePoint v k)-marks u (P*k)=k*(mass v-marks u P) := by
  rw [marks_mul hu,Nat.mul_sub]
  simp [mass,scalePoint,Int.natAbs_mul,Nat.mul_add]

theorem quote_mul (hu : Cycle u P) (a : Weights) (v : Point) (k : Nat) (w : Nat → Bool) :
    quote a (scalePoint v k) (P*k) w u=
      a.pad*(k*(mass v-marks u P))+a.err*mismatch w u (P*k) := by
  rw [quote,missing_mul hu]

/-- The original 1+3P candidate list still suffices at the joint horizon
Pq. Every sufficiently late start b on any fixed box x supplies such a
list. The tested budgets are per Pq departures, not per tick. -/
theorem joint (hh : HighwayFrom s T P v) (hp : 0<P) (x : Box) :
    ∃ U, ∀ b≥U, ∀ (q : Nat), 0<q → ∀ w, Cycle w q → ∀ (a : Weights) (z : Box) (r : Nat),
      let cs := catalogue (fun i => bit s x (b+i)) P
      let u := best a (scalePoint v q) (P*q) w cs
      let d := a.pad*(q*(mass v-marks u P))+a.err*mismatch w u (P*q)
      Member s u ∧ (Budget s z a w (P*q) r ↔ d≤r) ∧ (Outer s z a w (P*q) r ↔ d≤r) := by
  obtain ⟨U,he⟩ := orbit hh hp x
  refine ⟨U,fun b hb q hq w hw a z r => ?_⟩
  have hc := he b hb
  have hu := (best_spec hc a (scalePoint v q) (P*q) w).1
  have g := best_price (amplify hh q) (Nat.mul_pos hp hq) (target_mul hw P) hc a z r
  dsimp only at g
  rw [quote_mul (physical_period hh hp hu)] at g
  exact ⟨hu,g⟩

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.amplify
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.target_mul
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.missing_mul
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.quote_mul
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.joint
