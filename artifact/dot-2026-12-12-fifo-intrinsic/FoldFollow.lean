import FoldIntrinsic

/-!
# Witness-independent extension

Every occurrence of a signature follows every outgoing route from
it. In particular, if one of two trajectories sharing a completed
signature completes the next cut, then so does the other, with the
same normalized mark and the same delay. No period is assumed.
-/

namespace LangtonsAnt.FreshPieces.Fold
open DiagonalStrip EastExcursionReplay

variable {s : State} {X Y d : Int} {t n q : Nat} {l r : List Int}

theorem Complete.step (h : Complete s X Y l t) (e : Link l r d q) :
    Complete s (X+1) (Y+d) r (t+q) := by
  obtain ⟨a,Z,W,u,f,g⟩ := e
  have hb : s.pos.1<X+1 := by have := h.before;omega
  have hw : ∀ p : Point, X+1≤p.1 → s.board p=false :=
    fun p hp => h.white p (by omega)
  have he : ∃ N, ∀ i, N≤i → X+1≤(run s i).pos.1 := by
    refine ⟨t+q,?_⟩
    intro i hi
    have hx := congrArg Prod.fst (h.matching f (i-t)).1.1
    simp only [addPoint] at hx
    rw [show t+(i-t)=i by omega] at hx
    have := g.after (show u+q≤u+(i-t) by omega)
    omega
  obtain ⟨B,m,j,hj⟩ := complete_exists hb hw he
  have hz : Link l r d q := ⟨a,Z,W,u,f,g⟩
  obtain ⟨rfl,hd,hq⟩ := (h.link hj).unique hz
  have := h.order hj (by omega)
  rwa [show Y+d=B by omega,show t+q=j by omega]

theorem Complete.link_iff (h : Complete s X Y l t) :
    Link l r d q ↔ Complete s (X+1) (Y+d) r (t+q) :=
  ⟨h.step,fun g => ⟨s,X,Y,t,h,g⟩⟩

theorem Complete.follow (h : Complete s X Y l t) (e : Route n l r d q) :
    Complete s (X+n) (Y+d) r (t+q) := by
  induction e with
  | nil => simpa only [Int.natCast_zero,Int.add_zero,Nat.add_zero] using h
  | snoc _ g ih =>
    rw [Int.natCast_succ,←Int.add_assoc,←Int.add_assoc Y,←Nat.add_assoc]
    exact (ih h).step g

theorem Complete.route_iff (h : Complete s X Y l t) :
    Route n l r d q ↔ Complete s (X+n) (Y+d) r (t+q) := by
  refine ⟨h.follow,?_⟩
  intro g
  have hr := h.route g
  rwa [show Y+d-Y=d by omega,show t+q-t=q by omega] at hr

theorem Route.source (e : Route n l r d q) (hn : 0<n) :
    ∃ s X Y t, Complete s X Y l t := by
  induction e with
  | nil => omega
  | @snoc n l u r d e t q hr he ih =>
    by_cases hz : n=0
    · subst n
      obtain ⟨rfl,_,_⟩ := hr.unique .nil
      obtain ⟨s,X,Y,a,h,_⟩ := he
      exact ⟨s,X,Y,a,h⟩
    exact ih (by omega)

#print axioms Complete.link_iff
#print axioms Complete.route_iff
#print axioms Route.source

end LangtonsAnt.FreshPieces.Fold
