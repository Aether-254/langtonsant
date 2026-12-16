import RudderTrace

/-!
# All old-level contact indices before the new pivot

These are statements about the unedited orbit. In particular the
new pivot itself at u−2 is not counted.
-/
namespace LangtonsAnt.Pigment.Rudder
open Inlet Sluice Tack
open Wake (Below)
set_option maxHeartbeats 760000
variable {s : State} {f : FiniteState} {r : Direction} {o p : Point}
  {i t u : Nat}

theorem ten (a : High f t r o) (h : profile f.toState t r o 2=5) :
    Below (viewed f.toState t r o) 8 := by
  have v := (exact_test a.site a.high).1.mp h
  have e := (a.site.trigger (by have b := a.high;omega)).mpr v
  apply eight a.first
  rw [viewed,normalize_run]
  exact e.receipt

theorem twenty (a : High f t r o) (h : Ready f.toState t r o)
    (g : profile f.toState t r o 3=1) :
    Below (run (viewed f.toState t r o) 6) 12 := by
  obtain ⟨m,rfl,e⟩ := fresh a.site a.high
  rw [Ready,normalized] at h
  rw [normalized] at g
  rcases Yard.receipt e h with ⟨q,_⟩|⟨_,x,_⟩|⟨q,_⟩
  · omega
  · exact twelve (Tack.long e h) x
  omega

theorem indices (z : Span f r t u o p) (l : u<t+22) (b : i+2<u)
    (h : Bight.level r (run f.toState i).pos=Bight.level r o) :
    i=t ∨ (u=t+20 ∧ i=t+6) := by
  by_cases e : i=t
  · exact .inl e
  have v : t≤i := Nat.le_of_not_gt (fun w => (Int.ne_of_lt (z.first.site.past i w)) h)
  have d : weight (run (viewed f.toState t r o) (i-t)).pos=0 := by
    rw [viewed,←run_add,show t+(i-t)=i by omega]
    rw [Inlet.offset r o f.toState i] at h
    omega
  rcases Wake.roster z with ⟨q,w,_⟩|⟨q,g,w,_⟩|⟨q,g,w,_⟩|⟨_,w⟩
  · have m := ten z.first q (i-t) (by omega) (by omega);omega
  · have m := sixteen (Wake.light z.first q).1 g (i-t) (by omega) (by omega);omega
  · by_cases j : i<t+6
    · have m := six z.first.first (i-t) (by omega) (by omega);omega
    by_cases j' : i=t+6
    · exact .inr ⟨w,j'⟩
    have m := twenty z.first q g (i-t-6) (by omega) (by omega)
    rw [←run_add,show 6+(i-t-6)=i-t by omega] at m
    omega
  omega

#print axioms ten
#print axioms twenty
#print axioms indices
end LangtonsAnt.Pigment.Rudder
