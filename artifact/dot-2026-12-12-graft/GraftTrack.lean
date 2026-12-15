import GraftInstall
import SealPhase

/-!
# The outgoing half-plane protects the infinite continuation

The planted phase-two track translates immediately. Its phase-zero
standard read clock is anchored 102 updates after the first exit.
-/
namespace LangtonsAnt.Pigment.Graft
open Palette Fourteen Seal Ledger
set_option maxHeartbeats 750000
variable {s : State} {K t : Nat} {r : Direction} {Y : Int} {f : FiniteState}

theorem clock (h : Track s) : HighwayFrom s 0 104 (2,-2) := by
  intro i _
  have v := h.follows i
  have z := h.next.1.follows i
  rw [Nat.add_comm,run_add]
  refine ⟨?_,z.2.trans v.2.symm⟩
  rw [z.1,h.next.2,v.1]
  apply Prod.ext <;> simp only [addPoint] <;> omega

theorem anchor (h : Track s) : StandardHighwayFrom s 102 (2,-2) := by
  refine ⟨fun i _ => clock h i (Nat.zero_le _),?_⟩
  intro i
  rw [h.reads,hue,standardColor_eq_certifiedColor]
  unfold certifiedColor
  rw [show (102+i+2)%104=i%104 by omega]

theorem launched (h : radius f≤K) (a : Exit f.toState K t r Y) :
    Track (rotateState r (run (plant f K r Y).toState t)) := by
  apply track_of_seed (a.copied a.kept).heading
  have u : (rotateState r (run (plant f K r Y).toState t)).pos=((K:Int)+1,Y) :=
    (a.copied a.kept).edge
  rw [u]
  exact launch h a

theorem outbound (a : Exit s K t r Y) (p : Track (rotateState r (run s t))) (i : Nat) :
    SeedLive ((K:Int)+1) ((K:Int)+1+Y-2) (rotatePoint r (run s (t+i)).pos) := by
  have m := seed_stays p.heading p.matches i
  rw [rotate_run] at m
  have u : (rotateState r (run s t)).pos=((K:Int)+1,Y) := a.edge
  rw [u] at m
  rw [run_add]
  exact m

theorem outside_forever (a : Exit s K t r Y) (p : Track (rotateState r (run s t)))
    (i : Nat) : K<norm (run s (t+i)).pos := by
  have m := (outbound a p i).1
  rw [←norm_rotate r]
  unfold norm
  omega

theorem no_cross (a : Exit s K t r Y) (p : Track (rotateState r (run s t)))
    {j : Nat} (b : j<t) (i : Nat) : (run s j).pos≠(run s (t+i)).pos := by
  intro e
  have m := a.past j b
  rw [e] at m
  exact Nat.not_lt_of_ge m (outside_forever a p i)

theorem exact_anchor (p : Track (rotateState r (run s t))) :
    StandardHighwayFrom s (t+102) (rotatePoint (inverseRotation r) (2,-2)) := by
  have z := (anchor p).rotate (inverseRotation r)
  rw [rotateState_inverse] at z
  exact z.of_run

theorem standard (p : Track (rotateState r (run s t))) : EventuallyStandard s :=
  ⟨_,_,by unfold DiagonalDrift; cases r <;> decide,exact_anchor p⟩

#print axioms clock
#print axioms anchor
#print axioms launched
#print axioms outbound
#print axioms outside_forever
#print axioms no_cross
#print axioms exact_anchor
#print axioms standard
end LangtonsAnt.Pigment.Graft
