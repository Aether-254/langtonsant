import SealLines
import FourteenSeed
import TimeReversal
import SingleFlipReduction

/-!
# Removing the incoming-edge orientation ambiguity

The two possible poses with this midpoint are the east-facing seed
and the incoming edge viewed in reverse. The latter is impossible:
running its exact time reversal would stay in the seed half-strip,
whereas it must return to the western starting point.
-/
namespace LangtonsAnt.Pigment.Seal
open BoardTrace Fourteen TimeReversal
set_option maxHeartbeats 0
variable {s : State} {X Y : Int} {n : Nat} {ps : List Point}

theorem no_reverse (west : s.pos.1<X-1)
    (matchSeed : SeedMatch X (X+Y-2) (run s n).board)
    (hp : (run s n).pos=(X-1,Y)) (hd : (run s n).dir=.west) : False := by
  let t : State := ⟨(run s n).board,(X,Y),.east⟩
  have start : t=step (reverseC (run s n)) := by
    rw [step_reverseC]
    simp [t,hp,hd,oppositeC,move]
  have rev : run (reverseC (run s n)) n=reverseC s := by
    simpa using run_reverseC_run s 0 n
  have pos : 0<n := by
    by_cases e : n=0
    · subst n
      change s.pos=(X-1,Y) at hp
      rw [hp] at west
      omega
    omega
  have endEq : run t (n-1)=reverseC s := by
    rw [start]
    change run (run (reverseC (run s n)) 1) (n-1)=_
    rw [←run_add,show 1+(n-1)=n by omega,rev]
  have k := (seed_stays (s:=t) rfl matchSeed (n-1)).1
  rw [endEq] at k
  change X≤s.pos.1 at k
  omega

theorem pose (west : s.pos.1<X-1)
    (matchSeed : SeedMatch X (X+Y-2) (run s n).board)
    (edge : middle (run s n)=(2*X-1,2*Y)) :
    (run s n).pos=(X,Y) ∧ (run s n).dir=.east := by
  cases hd : (run s n).dir <;>
    simp only [middle,hd,move,Prod.mk.injEq] at edge
  · omega
  · exact ⟨by apply Prod.ext <;> simp only <;> omega,rfl⟩
  · omega
  · exact (no_reverse west matchSeed (by apply Prod.ext <;> simp only <;> omega) hd).elim

theorem capture (old : Fresh s X Y) (l : Listed (run s n).board X Y ps)
    (matchSeed : SeedMatch X (X+Y-2) (run s n).board) (yes : stamp X Y ps=true) :
    (run s n).pos=(X,Y) ∧ (run s n).dir=.east ∧ EventuallyStandard s := by
  obtain ⟨hp,hd⟩ := pose old.west matchSeed ((old.sealed l).mp yes)
  refine ⟨hp,hd,EventuallyStandard.of_run (n:=n) (seed_standard hd ?_)⟩
  rw [hp]
  exact matchSeed

#print axioms no_reverse
#print axioms pose
#print axioms capture
end LangtonsAnt.Pigment.Seal
