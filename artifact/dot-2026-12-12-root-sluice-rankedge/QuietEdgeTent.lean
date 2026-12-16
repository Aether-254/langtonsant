import QuietEdgeToll

/-!
# The exact flat-step excess formula

The past profile counts snapshots 0 through n, while the future
profile starts at n+1. Their idle accounts use transitions
[0,n) and [n,2n+3) respectively. The latter includes the
last transition into a terminal zero; its idle weight is zero.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankEdge
open RankClip (profile past future)
open RankArea (cost)
open Tubes (area)

def tent (n m i : Nat) := m-((n-i)+(i-n))

variable {s : State} {xs : List Point} {n a z : Nat}

theorem up (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p)
    (ha : a≤z) (hz : z≤n) : Ramp (profile s n xs) true a z := by
  refine ⟨ha,?_⟩
  intro i _ hi
  have := rising hd hb (i:=i) (by omega)
  exact ⟨by unfold low high;simp;omega,(lip hd hb i).2⟩

theorem down (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p)
    (ha : n≤a) (hz : a≤z) : Ramp (profile s n xs) false a z := by
  refine ⟨hz,?_⟩
  intro i hi _
  have := falling hd hb (i:=i) (by omega)
  exact ⟨by unfold low high;simp;omega,(lip hd hb i).1⟩

theorem triangle (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) (i : Nat) :
    tent n xs.length i≤profile s n xs i ∧ profile s n xs i≤xs.length := by
  unfold tent
  rcases Nat.le_total i n with hi|hi
  · have hh := holds (up hd hb hi (Nat.le_refl _))
    simp only [low,high,ite_true,peak hd hb] at hh
    omega
  have hh := holds (down hd hb (Nat.le_refl _) hi)
  simp only [low,high,Bool.false_eq_true,ite_false,peak hd hb] at hh
  omega

theorem prior (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    2*past s n xs=xs.length*(xs.length+1)+2*area (idle (profile s n xs)) 0 n := by
  have hh := (chain (up hd hb (Nat.zero_le n) (Nat.le_refl _))).2.2
  have ha := last (profile s n xs) (Nat.zero_le n)
  have hz := Tubes.append (profile s n xs) (a:=0) (y:=1) (z:=n+1) (by omega) (by omega)
  rw [RankClip.single] at hz
  rw [show 0+1=1 by rfl] at hh
  simp only [low,high,ite_true,start_zero hd hb,peak hd hb,Nat.zero_mul] at hh ha hz
  rw [←RankClip.previous hd hb,←RankClip.sum,Nat.mul_succ]
  omega

theorem later (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    2*future s n xs+xs.length=
      xs.length*xs.length+2*area (idle (profile s n xs)) n (2*n+3) := by
  have hh := (chain (down hd hb (Nat.le_refl _) (by omega : n≤2*n+3))).2.2
  have ha := last (profile s n xs) (by omega : n+1≤2*n+3)
  have hz := Tubes.append (profile s n xs) (by omega : n≤n+1) (by omega : n+1≤2*n+3)
  rw [RankClip.single] at hz
  have he := end_zero hd hb (Nat.le_refl _)
  simp only [low,high,Bool.false_eq_true,ite_false,he,peak hd hb,Nat.zero_mul] at hh ha hz
  rw [←RankClip.later hd hb,←RankClip.sum]
  omega

theorem identity (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    4*cost s n xs=xs.length*xs.length+area (idle (profile s n xs)) 0 (2*n+3) := by
  have hp := prior hd hb
  rw [Nat.mul_succ] at hp
  have := later hd hb
  have := RankClip.split hd hb
  rw [Tubes.append _ (Nat.zero_le n) (by omega)]
  omega

end LangtonsAnt.BlackCountBound.Sluice.RankEdge
