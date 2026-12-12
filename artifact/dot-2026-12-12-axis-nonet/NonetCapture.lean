import NonetCertificate
import ClusterCapture

namespace LangtonsAnt.FreshPieces.Nonet
open EastExcursionReplay

variable {s : State} {X : Int} {N : Nat}

/-- The observed prefix already contains a full directed seed. -/
theorem seed_before (hx : s.pos.1 < X)
    (hw : ∀ r : Point, X ≤ r.1 → s.board r=false)
    (he : X+27 ≤ (run s N).pos.1)
    (hc : (eastEntries X s N).length ≤ 9) :
    Cluster.Arrived s X N :=
  Cluster.seed_before valid checked hx hw he hc

theorem sparse_cut (hx : s.pos.1 < X)
    (hw : ∀ r : Point, X ≤ r.1 → s.board r=false)
    (he : X+27 ≤ (run s N).pos.1)
    (hc : (eastEntries X s N).length ≤ 9) :
    (∃ T, StandardHighwayFrom s T (2,2)) ∨ (∃ T, StandardHighwayFrom s T (2,-2)) :=
  (seed_before hx hw he hc).standard

theorem rotated_sparse_cut (r : Direction)
    (hx : (rotateState r s).pos.1 < X)
    (hw : ∀ p : Point, X ≤ p.1 → (rotateState r s).board p=false)
    (he : X+27 ≤ (run (rotateState r s) N).pos.1)
    (hc : (eastEntries X (rotateState r s) N).length ≤ 9) :
    (∃ T, StandardHighwayFrom s T (rotatePoint (inverseRotation r) (2,2))) ∨
    (∃ T, StandardHighwayFrom s T (rotatePoint (inverseRotation r) (2,-2))) := by
  rcases sparse_cut hx hw he hc with ⟨T,h⟩|⟨T,h⟩
  · exact .inl ⟨T,by simpa only [rotateState_inverse] using h.rotate (inverseRotation r)⟩
  · exact .inr ⟨T,by simpa only [rotateState_inverse] using h.rotate (inverseRotation r)⟩

theorem tenth_entry (hx : s.pos.1 < X)
    (hw : ∀ r : Point, X ≤ r.1 → s.board r=false)
    (he : X+27 ≤ (run s N).pos.1)
    (hn : ¬ EventuallyStandard s) : 10 ≤ (eastEntries X s N).length := by
  apply Nat.le_of_not_lt
  intro h
  rcases sparse_cut hx hw he (by omega) with ⟨T,hT⟩|⟨T,hT⟩
  · exact hn ⟨T,(2,2),by unfold DiagonalDrift; decide,hT⟩
  · exact hn ⟨T,(2,-2),by unfold DiagonalDrift; decide,hT⟩

#print axioms seed_before
#print axioms sparse_cut
#print axioms rotated_sparse_cut
#print axioms tenth_entry

end LangtonsAnt.FreshPieces.Nonet
