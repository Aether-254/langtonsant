import BasinSprayDiscoveries

/-!
# Any direction, any starting time

Both the set of distinct sites and the set of black discoveries
restart at the chosen left endpoint. No bound on the placement or
number of unqueried black sites is used.
-/
namespace LangtonsAnt.Basin.Spray
open Oblique.Clock Ripple.Fibre

def travel (s : State) (n : Nat) := peak (subPoint (run s n).pos s.pos)

theorem black_turn (r : Direction) (s : State) (n : Nat) :
    initiallyBlack (rotateState r s) n=initiallyBlack s n := by
  have he : readColor (rotateState r s)=readColor s := funext (rotate_readColor r s)
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh : blackTest (rotateState r s) n=blackTest s n := by
      apply Bool.eq_iff_iff.mpr
      rw [test,test,exact_fresh he,he]
    rw [count_step,count_step,ih,hh]

theorem align_range (s : State) (n : Nat) :
    ∃ r, (run (rotateState r s) n).pos.1-(rotateState r s).pos.1=(travel s n:Int) := by
  obtain ⟨r,hr⟩ := align (subPoint (run s n).pos s.pos)
  refine ⟨r,?_⟩
  rw [rotate_run,travel,←hr]
  cases r <;> simp only [rotateState,rotatePoint,subPoint] <;> omega

theorem orient_range (a b : Nat) (s : State) (n : Nat)
    (east : ∀ u : State, a*((run u n).pos.1-u.pos.1-9).toNat≤
      volume u n+b*initiallyBlack u n) :
    a*(travel s n-9)≤volume s n+b*initiallyBlack s n := by
  obtain ⟨r,hr⟩ := align_range s n
  have he := east (rotateState r s)
  have hv : volume (rotateState r s) n=volume s n := by
    rw [volume,volume,show readColor (rotateState r s)=readColor s from
      funext (rotate_readColor r s)]
  rw [hv,black_turn,hr,show ((travel s n:Int)-9).toNat=travel s n-9 by omega] at he
  exact he

theorem any (s : State) (n : Nat) :
    6*(travel s n-9)≤volume s n+36*initiallyBlack s n :=
  orient_range 6 36 s n (fun u => budget u n)

theorem window (s : State) (i n : Nat) :
    6*(peak (subPoint (run s (i+n)).pos (run s i).pos)-9)≤
      volume (run s i) n+36*initiallyBlack (run s i) n := by
  rw [run_add]
  exact any _ _

theorem finite_cost (s : State) (hf : FiniteSupport s.board) :
    ∃ M, ∀ n, initiallyBlack s n≤M := by
  obtain ⟨L,hL⟩ := hf
  refine ⟨L.length,fun n => ?_⟩
  apply (Survey.unique s s.board n).length_le_of_subset
  exact fun _ h => hL _ (Survey.arrivals_iff.mp h).2

theorem finite_classes {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (h : HighwayFrom s T P v) (hp : 0<P) :
    dark P (readColor (run s T))=[] := by
  obtain ⟨M,hM⟩ := finite_cost s hf
  obtain ⟨N,hN⟩ := (black_growth h hp).multiply (M+1)
  have he := hN N (Nat.le_refl _)
  have hu := hM (N+P*(M+1))
  rw [he] at hu
  apply List.length_eq_zero_iff.mp
  by_cases hh : 0<(dark P (readColor (run s T))).length
  · have := Nat.le_mul_of_pos_left (M+1) hh
    omega
  · omega

end LangtonsAnt.Basin.Spray
