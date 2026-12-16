import YardFork
import SkiffBits

/-!
# Exact first eligible passage in the q₂=3 branch

q₃=1 is both necessary and sufficient for a gap of 20. Otherwise
there is no hit of that height through local index 21, whether or
not a later record actually exists.
-/
namespace LangtonsAnt.Pigment.Yard
open Inlet Tack Sluice Palette
open Buoy (place)
set_option maxHeartbeats 850000
variable {s : State} {f : FiniteState} {r : Direction} {o p : Point}
  {n t u : Nat}

theorem receipt (e : Fresh s n) (q : histogram s n 2=3) :
    (histogram s n 3=0 ∧ (run s (n+3)).board (-3,1)=false) ∨
    (histogram s n 3=1 ∧ (run s (n+3)).board (-3,1)=true ∧
      (run s (n+3)).board (-3,0)=true) ∨
    (histogram s n 3=2 ∧ (run s (n+3)).board (-3,1)=true ∧
      (run s (n+3)).board (-3,0)=false) := by
  have v := e.off (by decide : (3:Int)≠2)
  rw [show (3-1:Int)=2 by rfl,e.three.mp q] at v
  have w := e.upper 3
  have l := bit_bound s (Q 3) (n+3)
  have h := Skiff.upper e (by decide : (3:Int)≠1)
  unfold upperHits at h
  unfold histogram
  rcases (show count s (Q 3) (n+3)=0 ∨ count s (Q 3) (n+3)=1 ∨
      count s (Q 3) (n+3)=2 by omega) with a|a|a
  · exact .inl ⟨a,Skiff.white.mp (show bit s (A 3) (n+3)=0 by omega)⟩
  · exact .inr (.inl ⟨a,Skiff.black.mp (show bit s (A 3) (n+3)=1 by omega),
      Skiff.black.mp (show bit s (Q 3) (n+3)=1 by omega)⟩)
  exact .inr (.inr ⟨a,Skiff.black.mp (show bit s (A 3) (n+3)=1 by omega),
    Skiff.white.mp (show bit s (Q 3) (n+3)=0 by omega)⟩)

theorem fork (a : High f t r o) (h : Ready f.toState t r o) :
    (profile f.toState t r o 3=1 ∧ Record f.toState (t+20) r (place r o (0,2))) ∨
    (profile f.toState t r o 3≠1 ∧ Delay (viewed f.toState t r o) 22) := by
  obtain ⟨m,rfl,e⟩ := fresh a.site a.high
  rw [Ready,normalized] at h
  rw [normalized]
  have x := Tack.long e h
  rcases receipt e h with ⟨q,u⟩|⟨q,u,v⟩|⟨q,u,v⟩
  · exact .inr ⟨by omega,side_exit x u
      (Lumen.first_lane e.toArrival (by decide) (by decide)) (white e.toArrival (by decide))⟩
  · obtain ⟨d,b,c⟩ := high_exit x u v (white e.toArrival (by decide))
    exact .inl ⟨q,finish (k:=19) a.site d b c rfl rfl⟩
  exact .inr ⟨by omega,low_exit x u v⟩

theorem twenty (a : High f t r o) (h : Ready f.toState t r o)
    (u : profile f.toState t r o 3=1) :
    Record f.toState (t+20) r (place r o (0,2)) := by
  rcases fork a h with ⟨_,v⟩|⟨b,_⟩
  · exact v
  contradiction

theorem gaps (a : Span f r t u o p) (h : Ready f.toState t r o) :
    (profile f.toState t r o 3=1 ∧ u=t+20 ∧ p=place r o (0,2)) ∨
    (profile f.toState t r o 3≠1 ∧ t+22≤u) := by
  rcases fork a.first h with ⟨q,z⟩|⟨q,d⟩
  · exact .inl ⟨q,Tack.unique a.last z (by rw [a.rise,Bight.shifted];rfl)⟩
  exact .inr ⟨q,wait_for a d⟩

theorem exact_twenty (a : Span f r t u o p) (h : Ready f.toState t r o) :
    t+20≤u ∧ (u=t+20 ↔ profile f.toState t r o 3=1) := by
  rcases gaps a h with ⟨_,_,_⟩|⟨_,_⟩ <;> omega

#print axioms receipt
#print axioms fork
#print axioms twenty
#print axioms gaps
#print axioms exact_twenty
end LangtonsAnt.Pigment.Yard
