import ScribeBranch

/-!
# Realizing the entire residual error budget

Fix a predictor and a prefix. Even if scoring waits until an
arbitrarily later K, the adversary can reserve the full unseen
capacity. After constructing the hard finite prefix, add any
remaining marks where they do not affect that prefix. Thus the
error guarantee applies even with the exact count C disclosed.
-/
namespace LangtonsAnt.Pigment.Scribe
open Ledger Fuse
set_option maxHeartbeats 0
variable {a : Forecast} {f : FiniteState} {n K C : Nat}

theorem force (c : Causal a) (d : f.black.Nodup) (n r : Nat) :
    ∃ g : FiniteState, g.black.Nodup ∧ g.black.length≤f.black.length+r ∧ Match f g n ∧
      ∃ k≥n, loss a f.toState n+r≤loss a g.toState k := by
  induction r with
  | zero =>
    exact ⟨f,d,by omega,⟨rfl,rfl,fun _ _ => rfl⟩,n,by omega,by omega⟩
  | succ r ih =>
    obtain ⟨g,b,u,w,k,l,v⟩ := ih
    obtain ⟨z,h,e,j,m,q,y⟩ := branch c b k
    exact ⟨z,h,by omega,w.trans ⟨j.pos,j.dir,shorten j.reads l⟩,m,by omega,by omega⟩

def residual (C : Nat) (xs : List Bool) := C - (model xs).black.length

theorem reset_late (c : Causal a) (f : FiniteState) (l : n≤K)
    (u : loss online f.toState n≤C) :
    ∃ g : FiniteState, g.black.Nodup ∧ g.black.length=C ∧ Match f g n ∧
      ∃ k≥K, loss a g.toState K+residual C (tape f.toState n)≤loss a g.toState k := by
  obtain ⟨m,d,r⟩ := trimmed f n
  unfold residual
  rw [realized]
  obtain ⟨z,b,y,w,k,e,h⟩ := force c d K (C-loss online f.toState n)
  obtain ⟨g,p,v,t⟩ := fill b k (show z.black.length≤C by omega)
  have cut : Match (trim f n) g K := w.trans ⟨t.pos,t.dir,shorten t.reads e⟩
  refine ⟨g,p,v,m.trans ⟨cut.pos,cut.dir,shorten cut.reads l⟩,k,e,?_⟩
  rw [c.same cut.pos cut.dir cut.reads,c.same t.pos t.dir t.reads]
  exact h

theorem after {g : FiniteState} (w : Same g.toState f.toState n) (u : g.black.length≤C) (l : n≤K) (k : Nat) :
    loss online g.toState k≤loss online g.toState K+residual C (tape f.toState n) := by
  have x := mono online g.toState l
  have e := copied w
  have b := upper g k
  unfold residual
  rw [realized]
  omega

#print axioms force
#print axioms reset_late
#print axioms after
end LangtonsAnt.Pigment.Scribe
