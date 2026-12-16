import CairnLadder

/-!
# Paired records expose a two-mark opening

From any sufficiently high east record, the first two forced
moves are south and west. The next record two levels higher
is at least six updates later. A horizontal separation by two
is therefore exactly the early neighbor witness needed by INLET.
-/
namespace LangtonsAnt.Pigment.Cairn
open Palette Inlet
open Buoy (place)
set_option maxHeartbeats 760000
variable {s : State} {f : FiniteState} {r : Direction} {o p : Point} {t u : Nat}

theorem automatic (a : Arrival s t) :
    (run s t).board (0,0)=false ∧ (run s t).board (0,-1)=false := by
  obtain ⟨n,e⟩ := Nat.le.dest a.late
  rw [Nat.add_comm] at e
  subst t
  refine ⟨?_,a.automatic.1⟩
  rw [board_unchanged_of_avoids]
  · exact a.clean _ (by decide)
  intro i l h
  have v := a.past i l
  rw [h] at v;contradiction

theorem turnback (x : s.pos=(0,0)) (d : s.dir=.east)
    (a : s.board (0,0)=false) (b : s.board (0,-1)=false) :
    (run s 2).pos=(-1,-1) := by
  have u : (step s).pos=(0,-1) := by
    change move s.pos (turn (s.board s.pos) s.dir)=_
    rw [x,a,d];rfl
  have v : (step s).dir=.south := by
    change turn (s.board s.pos) s.dir=_
    rw [x,a,d];rfl
  change move (step s).pos (turn (flip s.board s.pos (step s).pos) (step s).dir)=_
  rw [u,v,x,flip_other _ (by decide),b];rfl

theorem retreat (z : Record f.toState t r o) (b : 2*(radius f:Int)+2<Bight.level r o) :
    (run f.toState (t+2)).pos=Sill.pivot r o := by
  have e := z.arrival b
  have a := automatic e
  apply (Inlet.here r o f.toState (t+2) (-1,-1)).mpr
  rw [run_add]
  exact turnback e.origin e.east a.1 a.2

theorem climb (s : State) (r : Direction) (l : t≤u) :
    Bight.level r (run s u).pos≤Bight.level r (run s t).pos+((u-t:Nat):Int) := by
  obtain ⟨m,rfl⟩ := Nat.le.dest l
  have v := rising (run (chart s r) t) m
  rw [←run_add,chart_pos,chart_pos] at v
  rwa [Nat.add_sub_cancel_left]

theorem gap (z : Record f.toState t r o) (v : Record f.toState u r p)
    (b : 2*(radius f:Int)+2<Bight.level r o) (d : Bight.level r p=Bight.level r o+2) :
    t+6≤u := by
  have q := earlier z v (by omega)
  have k := climb f.toState r (Nat.le_of_lt q)
  rw [v.endAt,z.endAt] at k
  have l := climb f.toState r (t:=t+2) (u:=u) (by omega)
  rw [v.endAt,retreat z b,Sill.pivot_height] at l
  omega

theorem side (r : Direction) (o : Point) : place r (place r o (2,0)) (-2,0)=o := by
  cases r <;> apply Prod.ext <;> simp only [place,rotatePoint,addPoint] <;> omega

theorem pair (z : Record f.toState t r o) (v : Record f.toState u r (place r o (2,0)))
    (b : 2*(radius f:Int)+2<Bight.level r o) : Seen f.toState u r (place r o (2,0)) := by
  have d := gap z v b (by rw [Bight.shifted];rfl)
  exact ⟨t,by omega,by rw [side,z.endAt]⟩

theorem forbidden (a : ¬Quay.Direct f 2) :
    ∃ K : Nat, ∀ t r o, (K:Int)<Bight.level r o → Record f.toState t r o →
      ∀ u, ¬Record f.toState u r (place r o (2,0)) := by
  obtain ⟨K,h⟩ := Inlet.exclusion a
  refine ⟨K+2*radius f+2,?_⟩
  intro t r o l z u w
  obtain ⟨i,y,x⟩ := pair z w (by omega)
  have m : (K:Int)<Bight.level r (place r o (2,0)) := by
    rw [Bight.shifted,show weight (2,0)=2 by rfl];omega
  have e := h u r _ m w i (by omega) x
  omega

#print axioms automatic
#print axioms turnback
#print axioms retreat
#print axioms climb
#print axioms gap
#print axioms pair
#print axioms forbidden
end LangtonsAnt.Pigment.Cairn
