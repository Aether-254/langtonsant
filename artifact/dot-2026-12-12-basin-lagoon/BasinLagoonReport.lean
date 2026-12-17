import BasinLagoonTurn

/-!
# Two-rank peak pressure for physical translating tails

Charge is deterministic in the original trajectory. Matching
counts only phases at inward offset two whose projected peak
lies over a wall contact, not other phases at the same rank.
-/
namespace LangtonsAnt.Basin.Lagoon
open Grid Gulf Pier Jetty Buoy Quay Marina Delta Estuary

variable {s : State} {q : Bool} {r x y X : Int} {P k n i j b : Nat} {l : List Int}

variable {L H d a : Int} {T : Nat} {v : Point}

theorem Meter.dense {A R Z : Nat} (m : Meter A R Z) (b : R≤A) (t : A+R≤k) :
    2*A≤Z ∧ 4*A≤Z+k ∧ 18*A≤3*Z+7*k ∧ (A=k → 11*k≤3*Z) := by
  obtain ⟨_,_⟩ := m
  omega

theorem Charge.dense (u : Charge s q P k r d) (w : Wall s q P k r a) :
    let A := (phases s q P r 0).length
    let Z := (matching s q P k r d).length
    2*A≤Z ∧ 4*A≤Z+k ∧ 18*A≤3*Z+7*k ∧ (A=k → 11*k≤3*Z) := by
  have t := lengths k (columns s q P k r)
  unfold Wall at w
  rw [w.card] at t
  exact Meter.dense u (by omega) w.space

theorem physical (h : HighwayFrom s T P v) (f : FiniteSupport s.board)
    (p : 0<P) (a : 0<k) (x : v.1=(k:Int)) (d : v.1+sign q v.2=0)
    (e : ∀ i, i<P → L≤rank (run s T) q i ∧ rank (run s T) q i≤H) :
    Charge (run s T) q P k L 1 ∧ Charge (run s T) q P k H (-1) := by
  have m := onward h p a x d
  have t := finiteSupport_run s f T
  obtain ⟨X,_,c⟩ := DiagonalStrip.fresh_east_cut t
  exact ⟨lower m (X:=X) c (fun i hi => (e i hi).1),
    upper m t (fun i hi => (e i hi).2)⟩

end LangtonsAnt.Basin.Lagoon
