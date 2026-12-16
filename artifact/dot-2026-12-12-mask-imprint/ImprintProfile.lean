import ImprintFirst

/-!
# Why a matching geometry forces a primitive read block on the first circuit
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Imprint

open Punch.Bright

variable {m : List Bool} {z k : Nat}

/-- On an arbitrary raw circuit the P-read spelling might be repeated.
    If its true read root realizes this mask, that shorter period would
    also be a whole number of L-steps. This forces Q=P. -/
theorem irreducible (hm : Primitive m) (hc : Circuit (advance m) z k)
    (hj : Joint m (shrink (label m z k))) : Primitive (label m z k) := by
  let w := label m z k
  let s := body m z
  let p := half m.length
  have hw : 0<w.length := (actual hc).1
  obtain ⟨_,_,_,hf,hp⟩ := graph_test hc
  have ht : Timed s (stampAt m k) (shrink w) := Audit.root_timed.mpr (timed hc)
  have hu : Travel s (shrink w).length := ⟨_,_,Gauge.moves ht hj.2.1⟩
  obtain ⟨_,hr,v,T,hv,ha,ht'⟩ := hj
  obtain ⟨j,hj',_,he⟩ := joint_bound hm ha hv hr ht'
  change (shrink w).length=tick p j at he
  rw [he] at hu
  have hd : k∣j := (hp.travel hf j).mp hu
  have hle : tick p k≤tick p j := Nat.mul_le_mul_left _ (Nat.le_of_dvd hj' hd)
  have hs : w.length=tick p k := label_size m z k
  rw [shrink_length hw] at he
  exact (root_eq_iff hw).mp (Nat.le_antisymm (Nat.le_of_dvd hw (root_dvd hw))
    (hs.symm ▸ (show tick p k≤rootLen w by rwa [he])))

theorem true_root (hm : Primitive m) (hc : Circuit (advance m) z k)
    (hj : Joint m (shrink (label m z k))) : Joint m (label m z k) := by
  have hh := irreducible hm hc hj
  rwa [shrink_fixed hh] at hj

theorem accepted (hm : Primitive m) (hc : Circuit (advance m) z k)
    (hj : Joint m (label m z k)) : Accept m z k := by
  have he : encode m (body m z)=z := by
    obtain ⟨x,hx,rfl,_⟩ := circuit_iff.mp hc
    exact (advance_iff.mp (hx 0)).1
  exact (Turns.identify hm hj (label_size m z k) he (graph_test hc).2.2.2.2.period
    (timed hc)).1

theorem agrees_iff (hm : Primitive m) (hc : Circuit (advance m) z k) :
    agrees m (label m z k)=true ↔ Stamp m z k := by
  have hd : m.length∣(label m z k).length := by
    rw [label_size]
    exact Nat.dvd_trans (half_dvd _) (Nat.dvd_mul_right _ _)
  rw [predicts (actual hc) hm.1 hd]
  refine ⟨fun hj => (accepted hm hc (true_root hm hc hj)).2,fun hs => ?_⟩
  have hh := Turns.joint hm ⟨hc,hs⟩
  rwa [shrink_fixed hh.2.1]

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Imprint

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Imprint.irreducible
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Imprint.true_root
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Imprint.accepted
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Imprint.agrees_iff
