import PocketPairs
import PocketUpper

/-!
# One observation threshold for every initial radius

The read bound is necessary even with the initial pose and exact
black count, and sufficient for an observer given the colors only.
For boxes too small to contain any realization a constant decision
uses no colors.
-/
namespace LangtonsAnt.Pigment.Pocket
open Dial Fuse Meter SpanRay
set_option maxHeartbeats 0
variable {R n c : Nat} {f g : FiniteState} {P : State → Prop}
    {s : State} {i : Fin 104}

theorem identifies (h : Plan) (long : budget R≤n) (old : Bounded s R) :
    screen R (sample s n)=true ↔ Immediate s := possible h long old

theorem last_read (z : Plan) (a : Bounded f.toState R) (b : Bounded g.toState R)
    (h : Twins (budget R-1) c f g) :
    readColor f.toState (budget R-1)≠readColor g.toState (budget R-1) := by
  intro eq
  have e : sample f.toState (budget R)=sample g.toState (budget R) := by
    simp only [sample,List.map_inj_left,List.mem_range]
    intro k l
    by_cases x : k=budget R-1
    · rw [x];exact eq
    exact h.same k (by omega)
  have y := (identifies z (Nat.le_refl _) a).mpr h.good
  rw [e] at y
  exact h.bad ((identifies z (Nat.le_refl _) b).mp y)

theorem pair (z : Plan) (d : TargetOK) (r : 3≤R) :
    ∃ c f g, 12≤c ∧ c≤23 ∧ Twins (budget R-1) c f g ∧
      Bounded f.toState R ∧ Bounded g.toState R ∧
      readColor f.toState (budget R-1)≠readColor g.toState (budget R-1) := by
  obtain ⟨k,a,b,l,u,t,x,y⟩ := hard z.size d r
  exact ⟨k,a,b,l,u,t,x,y,last_read z x y t⟩

theorem cutoff (z : Plan) (d : TargetOK) (eq : ∀ u : FiniteState, P u.toState ↔ Immediate u.toState) :
    (SpanRay.ColorJudge P R n ↔ budget R≤n) ∧ (SpanRay.PoseJudge P R n ↔ budget R≤n) := by
  have up : budget R≤n → SpanRay.ColorJudge P R n :=
    fun l => ⟨screen R,fun u _ h => (identifies z l h).trans (eq u).symm⟩
  have extra : SpanRay.ColorJudge P R n → SpanRay.PoseJudge P R n := by
    rintro ⟨test,ok⟩
    exact ⟨fun _ _ _ => test,ok⟩
  have down : SpanRay.PoseJudge P R n → budget R≤n := by
    rintro ⟨test,ok⟩
    by_cases e : budget R≤n
    · exact e
    have r : 3≤R := by
      by_cases l : R≤2
      · rw [tiny l] at e;omega
      omega
    obtain ⟨_,x,y,_,_,w,a,b⟩ := hard z.size d r
    have t := w.shorten (m:=n) (by omega)
    have yes := (ok x t.left a).mpr ((eq x).mpr t.good)
    rw [t.sizeL,←t.sizeR,t.pos,t.dir,t.agree] at yes
    exact (t.bad ((eq y).mp ((ok y t.right b).mp yes))).elim
  exact ⟨⟨fun j => down (extra j),up⟩,⟨down,fun l => extra (up l)⟩⟩

#print axioms identifies
#print axioms last_read
#print axioms pair
#print axioms cutoff
end LangtonsAnt.Pigment.Pocket
