import FoldLink

/-!
# Composing independently witnessed edges

An intrinsic route records its number of columns, total rise, and
total duration. The physical witnesses of its edges may be entirely
different trajectories. Its common large-fuel realization is a
half-plane reference. In particular, a nonempty closed route builds
a finite-support translating seed.
-/

namespace LangtonsAnt.FreshPieces.Fold

inductive Route : Nat → List Int → List Int → Int → Nat → Prop
  | nil {l} : Route 0 l l 0 0
  | snoc {n l u r d e t q} : Route n l u d t → Link u r e q →
      Route (n+1) l r (d+e) (t+q)

variable {s : State} {n t u q q' : Nat} {X Y W d d' : Int} {l r r' : List Int}

theorem Route.stable (h : Route n l r d q) :
    ∃ N, ∀ F, N≤F → climb F l n=r ∧ winding F l n=d ∧ elapsed F l n=q ∧
      Reference (seed F l) q (n,d) (seed F r) := by
  induction h with
  | nil => exact ⟨0,fun _ _ => ⟨rfl,rfl,rfl,.refl _⟩⟩
  | @snoc n l u r d e t q _ he ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨M,hM⟩ := he.stable
    refine ⟨N+M,?_⟩
    intro F hF
    obtain ⟨ha,hy,ht,hr⟩ := hN F (by omega)
    obtain ⟨_,_,hb,hz,hq,hs⟩ := hM F (by omega)
    rw [climb,winding,elapsed,ha,hy,ht,hb,hz,hq]
    have hw : (((n+1:Nat):Int),d+e)=addPoint (1,e) (n,d) := by
      apply Prod.ext <;> simp only [addPoint,Int.natCast_succ] <;> omega
    exact ⟨rfl,rfl,rfl,by rw [hw];exact hr.compose hs (show (0:Int)≤1 by decide)⟩

theorem Route.unique (h : Route n l r d q) (g : Route n l r' d' q') :
    r=r' ∧ d=d' ∧ q=q' := by
  obtain ⟨N,hN⟩ := h.stable
  obtain ⟨M,hM⟩ := g.stable
  obtain ⟨ha,hy,ht,_⟩ := hN (N+M) (by omega)
  obtain ⟨ha',hy',ht',_⟩ := hM (N+M) (by omega)
  exact ⟨ha.symm.trans ha',hy.symm.trans hy',ht.symm.trans ht'⟩

theorem Route.positive (h : Route n l r d q) (hn : 0<n) : 0<q := by
  cases h with
  | nil => omega
  | snoc _ h => have := h.positive;omega

theorem Route.pump (h : Route n l l d q) (hn : 0<n) :
    0<q ∧ ∃ N, ∀ F, N≤F → FiniteSupport (seed F l).board ∧
      HighwayFrom (seed F l) 0 q (n,d) := by
  obtain ⟨N,hN⟩ := h.stable
  refine ⟨h.positive hn,N,?_⟩
  intro F hF
  have hr := (hN F hF).2.2.2
  refine ⟨seed_finite _ _,?_⟩
  intro i _
  rw [Nat.add_comm i q]
  exact ⟨(hr i).1.1,(hr i).1.2.1⟩

theorem Complete.route (h : Complete s X Y l t)
    (g : Complete s (X+n) W r u) : Route n l r (W-Y) (u-t) := by
  induction n generalizing W r u with
  | zero =>
    rw [Int.natCast_zero,Int.add_zero] at g
    obtain ⟨rfl,rfl,rfl⟩ := h.unique g
    rw [Int.sub_self,Nat.sub_self]
    exact .nil
  | succ n ih =>
    rw [Int.natCast_succ,←Int.add_assoc] at g
    obtain ⟨B,m,i,hm⟩ := h.between g (A:=X+n) (by omega) (by omega)
    have hi := hm.order g (by omega)
    have ht : t≤i := by
      by_cases hz : n=0
      · rw [hz,Int.natCast_zero,Int.add_zero] at hm
        exact Nat.le_of_eq (h.unique hm).2.2
      exact Nat.le_of_lt (h.order hm (by omega))
    have hr := (ih hm).snoc (hm.link g)
    rwa [show B-Y+(W-B)=W-Y by omega,show i-t+(u-i)=u-t by omega] at hr

#print axioms Route.stable
#print axioms Route.unique
#print axioms Route.pump
#print axioms Complete.route

end LangtonsAnt.FreshPieces.Fold
