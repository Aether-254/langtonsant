import KiteImpact

/-!
# Three active additions after a diamond exit

The first time i outside the original diamond is common to both runs.
The normalized east launch time t is i or i+1, with effective radius
L=K or L=K+1 respectively. Any intervening white release is common too.
The three marks are in shells L+1, L+2, L+4. All later positions lie
strictly outside the effective diamond on one diagonal side.
-/
namespace LangtonsAnt.Pigment.Kite
open Palette Dock Ledger
set_option maxHeartbeats 820000
variable {K L t i X N R : Nat} {r : Direction} {Y : Int} {f g : FiniteState}

theorem First.copied (a : First f.toState K i) (m : Match f g t) (u : i≤t) :
    First g.toState K i := by
  refine ⟨?_,?_,a.late⟩
  · intro j b
    rw [(m.pose (by omega : j≤t)).1]
    exact a.past j b
  rw [(m.pose u).1]
  exact a.new

theorem Choice.copied (a : Choice f.toState K i L t r) (m : Match f g t) :
    Choice g.toState K i L t r := by
  rcases a with p|⟨e,b,d,w⟩
  · exact .inl p
  refine .inr ⟨e,b,?_,?_⟩
  · rw [(m.pose (by omega : i≤t)).2]
    exact d
  exact (m.reads i (by omega)).trans w

structure Launch (f g : FiniteState) (N R K i L t : Nat) (r : Direction) (X : Nat)
    (Y : Int) : Prop where
  original : First f.toState K i
  sameExit : First g.toState K i
  selected : Choice f.toState K i L t r
  sameRelease : Choice g.toState K i L t r
  entry : Entry f.toState L t r X Y
  sameEntry : Entry g.toState L t r X Y
  pose : Match f g t
  added : g.black=f.black++patch starter X r Y
  shells : (patch starter X r Y).map size=[L+1,L+2,L+4]
  exposed : ∀ p∈patch starter X r Y,
    ∃ j∈[0,3,39], (run g.toState (t+j)).pos=p
  extension : Extension f g N R 3
  shielded : ∀ k, (L:Int)<weight (rotatePoint r (run g.toState (t+k)).pos)
  excursion : rotatePoint r (run g.toState (t+50)).pos=addPoint (hub X Y) (-1,3)
  phase : Fuse.Signal (run g.toState (t+290)) 0
  highway : ∃ v, DiagonalDrift v ∧ HighwayFrom g.toState (t+290) 104 v ∧
    StandardHighwayFrom g.toState (t+392) v

theorem shell (f : FiniteState) (N R K : Nat)
    (old : 2*radius f≤K) (l : 2*(norm f.pos+N)≤K) (far : 2*R≤K) :
    ∃ g, ∃ i>N, ∃ L t r X Y, Launch f g N R K i L t r X Y := by
  obtain ⟨i,b,p⟩ := leave f.toState l
  obtain ⟨L,t,r,X,Y,c,a⟩ := launch p old
  have v := c.bounds
  have enough : 2*radius f≤L := by omega
  have m := a.kept
  have e := a.phase enough
  exact ⟨attach f starter X r Y,i,b,L,t,r,X,Y,p,p.copied m v.1,c,c.copied m,
    a,a.copied m,m,rfl,a.marks,fun _ h => a.hits enough h,
    a.activated enough (by omega) (by omega),a.shield enough,
    a.behind enough,e,Keel.clocked e⟩

theorem lift (f : FiniteState) (N R : Nat) :
    ∃ g, ∃ i>N, ∃ L t r X Y, Launch f g N R (2*Graft.radiusFor f N R) i L t r X Y :=
  shell f N R _ (by unfold Graft.radiusFor;omega) (by unfold Graft.radiusFor;omega)
    (by unfold Graft.radiusFor;omega)

theorem distant (f : FiniteState) (N R : Nat) : ∃ g, Extension f g N R 3 := by
  obtain ⟨g,_,_,_,_,_,_,_,p⟩ := lift f N R
  exact ⟨g,p.extension⟩

#print axioms First.copied
#print axioms Choice.copied
#print axioms shell
#print axioms lift
#print axioms distant
end LangtonsAnt.Pigment.Kite
