import NoisyBorder

/-!
# Exact all-ones rate in an arbitrary target unit
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

open Wheel Cost

variable {s : State} {v : Point} {T P q : Nat}

theorem full_candidate (hh : HighwayFrom s T P v) (hp : 0<P) (z : Box) :
    ∃ u, Member s u ∧ Common s u ∧ marks u P=mass v := by
  obtain ⟨t,_,he,_⟩ := event_schedule hh z.a z.b z.c z.d
  let u := fun i => bit s z (t+i)
  have hu : Common s u := ⟨z,t,fun _ => rfl⟩
  have hc : Cycle u P := by
    intro i
    dsimp only [u]
    rw [←Nat.add_assoc]
    exact he _ (by omega)
  have hm : Member s u := ⟨fun _ => ⟨t,z,fun _ _ => rfl⟩,P,hp,hc⟩
  exact ⟨u,hm,hu,(full_mass hh hp hm).mp hu⟩

theorem charge_ones (a : Weights) (v : Point) (P : Nat) (u : Nat → Bool) :
    quote a v P ones u=a.pad*(mass v-marks u P)+a.err*(P-marks u P) := by
  have hm := mismatch_ones u P
  rw [quote,show mismatch ones u P=P-marks u P by omega]

theorem ones_optimizer (hh : HighwayFrom s T P v) (hp : 0<P)
    (a : Weights) (z : Box) (r : Nat) :
    (Budget s z a ones P r ↔ a.err*(P-mass v)≤r) ∧
    (Outer s z a ones P r ↔ a.err*(P-mass v)≤r) := by
  obtain ⟨u,hu,_,hm⟩ := full_candidate hh hp z
  have hf : Floor s a v P ones (quote a v P ones u) := by
    intro x hx
    have h := marks_bound hh hp hx
    rw [charge_ones,charge_ones,hm,Nat.sub_self,Nat.mul_zero,Nat.zero_add]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left h _)) (Nat.le_add_left _ _)
  have hg := optimizer hh hp (w:=ones) (fun _ => rfl) hu hf z r
  rw [charge_ones,hm,Nat.sub_self,Nat.mul_zero,Nat.zero_add] at hg
  exact hg

theorem ones_unit (hh : HighwayFrom s T P v) (hp : 0<P) (hq : 0<q)
    (a : Weights) (z : Box) (r : Nat) :
    (Budget s z a ones q r ↔ q*(a.err*(P-mass v))≤P*r) ∧
    (Outer s z a ones q r ↔ q*(a.err*(P-mass v))≤P*r) := by
  rw [←budget_scale hp,←outer_scale hp,Nat.mul_comm q P]
  have he := ones_optimizer (amplify hh q) (Nat.mul_pos hp hq) a z (P*r)
  have hg : mass (scalePoint v q)=q*mass v := by
    simp [scalePoint,mass,Int.natAbs_mul,Nat.mul_add]
  rw [hg,Nat.mul_comm P q,←Nat.mul_sub,Nat.mul_left_comm a.err q] at he
  rwa [Nat.mul_comm P q]

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.full_candidate
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.charge_ones
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.ones_optimizer
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.ones_unit
