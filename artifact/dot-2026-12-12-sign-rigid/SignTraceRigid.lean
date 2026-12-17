import SignRigidSource
import SignRigidTable

/-!
# Canonical rigidity from a square clock and a raw marker

The clock data is a single four-step coincidence bit at each late
time, equivalently the five-move Hamming scalar. A raw seed marker
after the cutoff selects the handedness and the starting phase.
The heading of the physical ant there selects the actual rotation.
No finite support assumption is needed on this source.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Rigid

variable {s z : State} {t T : Nat}

theorem guide : Guide highwaySeed.toState 208 := guide_if checked

theorem at_marker (hr : Repeats s T 104) (ht : T≤t)
    (h : Seeded s highwaySeed.toState t 208) :
    StandardHighwayFrom s t (rotatePoint (run s t).dir (-2,-2)) :=
  cut guide hr ht h

theorem square_criterion :
    EventuallyStandard s ↔ Fixed s 104 4 ∧ Marker s highwaySeed.toState 208 :=
  marker_iff guide

theorem scalar_criterion :
    EventuallyStandard s ↔
      (∃ T, ∀ i, T≤i → H s i 5=H s (i+104) 5) ∧
      Marker s highwaySeed.toState 208 := by
  rw [square_criterion,fixed_scalar]

theorem cluster_criterion :
    EventuallyStandard s ↔
      Fixed s 104 4 ∧ ∃ z, Cluster s z ∧ EventuallyStandard z := by
  constructor
  · intro h
    exact ⟨finite.mp (settle h) 4,_,canonical h,0,(-2,-2),
      diagonal_rotated_southwest .north,highwaySeed_standard⟩
  rintro ⟨h,z,hz,he⟩
  exact standard_limit guide h hz he

theorem lift (hs : Stable s 104) (hz : Cluster s z) (he : EventuallyStandard z) :
    EventuallyStandard s := standard_limit guide (finite.mp hs 4) hz he

end LangtonsAnt.SignTrace.Grid.Local.Limit.Rigid
