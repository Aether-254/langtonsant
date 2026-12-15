import GraftTrack

/-!
# An arbitrarily far fourteen-site extension of every finite initial board

For each eligible choice of square, the extension agrees until its
first departure and all later reads occur strictly outside the square.
The initial board is modified only by appending fourteen distinct
new points. No deletions or pose changes are made.
-/
namespace LangtonsAnt.Pigment.Graft
open Palette Fourteen Seal Ledger
set_option maxHeartbeats 800000
variable {f g : FiniteState} {K t N R : Nat} {r : Direction} {Y : Int}

structure Installation (f : FiniteState) (K t : Nat) (r : Direction) (Y : Int) : Prop where
  enough : radius f≤K
  original : Exit f.toState K t r Y
  preserved : Match f (plant f K r Y) t
  patched : Exit (plant f K r Y).toState K t r Y
  future : Track (rotateState r (run (plant f K r Y).toState t))

theorem around (f : FiniteState) (old : radius f≤K) (room : norm f.pos+N≤K) :
    ∃ t>N, ∃ r Y, Installation f K t r Y := by
  obtain ⟨t,n,r,Y,e⟩ := depart f.toState room
  exact ⟨t,n,r,Y,old,e,e.kept,e.copied e.kept,launched old e⟩

theorem Installation.placement (p : Installation f K t r Y) :
    (∀ x∈extra K r Y, K<norm x ∧ norm x≤K+6) ∧
    (∃ x∈extra K r Y, norm x=K+1) ∧ (∃ x∈extra K r Y, norm x=K+6) :=
  ⟨fun _ => shells p.original.side,endpoints p.original.side⟩

theorem Installation.motion (p : Installation f K t r Y) :
    StandardHighwayFrom (plant f K r Y).toState (t+102)
      (rotatePoint (inverseRotation r) (2,-2)) ∧
    ∀ i, SeedLive ((K:Int)+1) ((K:Int)+1+Y-2)
      (rotatePoint r (run (plant f K r Y).toState (t+i)).pos) :=
  ⟨exact_anchor p.future,outbound p.patched p.future⟩

theorem Installation.sides (p : Installation f K t r Y) (i : Nat) :
    norm (run (plant f K r Y).toState i).pos≤K ↔ i<t := by
  refine ⟨?_,p.patched.past i⟩
  intro a
  by_cases b : i<t
  · exact b
  obtain ⟨j,rfl⟩ := Nat.le.dest (show t≤i by omega)
  exact (Nat.not_lt_of_ge a (outside_forever p.patched p.future j)).elim

theorem Installation.same (p : Installation f K t r Y) (b : N≤t) :
    Match f (plant f K r Y) N :=
  ⟨rfl,rfl,shorten p.preserved.reads b⟩

def radiusFor (f : FiniteState) (N R : Nat) :=
  max R (max (radius f) (norm f.pos+N))

theorem prepared (f : FiniteState) (N R : Nat) :
    ∃ t>N, ∃ r Y, Installation f (radiusFor f N R) t r Y :=
  around _ (by unfold radiusFor;omega) (by unfold radiusFor;omega)

structure Extension (f g : FiniteState) (N R : Nat) : Prop where
  cells : ∃ ps : List Point, g.black=f.black++ps ∧ ps.length=14 ∧ ps.Nodup ∧
    ∀ p∈ps, p∉f.black ∧ R<norm p
  exactPrice : g.black.length=f.black.length+14
  cleanList : f.black.Nodup → g.black.Nodup
  agreement : Match f g N
  result : EventuallyStandard g.toState

theorem Installation.gives (p : Installation f K t r Y) (n : N≤t) (b : R≤K) :
    Extension f (plant f K r Y) N R := by
  refine ⟨⟨extra K r Y,rfl,size ..,distinct ..,?_⟩,exact_price ..,
    fun d => clean d p.enough _ _,p.same n,standard p.future⟩
  intro x h
  exact ⟨fun a => new_cells p.enough _ _ x a h,Nat.lt_of_le_of_lt b (p.placement.1 _ h).1⟩

theorem distant (f : FiniteState) (N R : Nat) : ∃ g, Extension f g N R := by
  obtain ⟨_,a,_,_,p⟩ := prepared f N R
  exact ⟨_,p.gives (Nat.le_of_lt a) (by unfold radiusFor;omega)⟩

#print axioms around
#print axioms Installation.placement
#print axioms Installation.motion
#print axioms Installation.sides
#print axioms Installation.same
#print axioms prepared
#print axioms Installation.gives
#print axioms distant
end LangtonsAnt.Pigment.Graft
