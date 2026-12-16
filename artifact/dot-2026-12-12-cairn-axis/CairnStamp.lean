import SillUnion

/-!
# The exact historical toll on a pivot line

At time T=t−2, every black site on the line had exactly one
earlier visit. The pivot itself is thus queried a second time
at T. Failure of direct two-mark completion forces a distinct
other site with a single visit, before T, in the indicated set.
-/
namespace LangtonsAnt.Pigment.Cairn
open Inlet Palette Sill
open Buoy (place)
set_option maxHeartbeats 780000
variable {f : FiniteState} {s : State} {t i j T : Nat} {p o : Point} {r : Direction}

def Single (s : State) (T : Nat) (p : Point) :=
  ∃ i<T, (run s i).pos=p ∧ ∀ j<T, (run s j).pos=p → j=i

theorem no_repeat (a : Arrival s t) (h : weight p= -2)
    (u : i<j) (l : j+2<t) (x : (run s i).pos=p) (y : (run s j).pos=p) : False := by
  have w := (a.ink (m:=j) (by omega) h).mpr ⟨i,u,x⟩
  have q := a.two l (by rw [y,h])
  unfold readColor at q
  rw [y,w] at q
  contradiction

theorem once (z : Record f.toState t r o) (b : 2*(radius f:Int)+2<Bight.level r o)
    (h : weight p= -2) (l : i+2<t) (x : (run f.toState i).pos=place r o p) :
    Single f.toState (t-2) (place r o p) := by
  refine ⟨i,by omega,x,?_⟩
  intro j k y
  have u := (Inlet.here ..).mp x
  have v := (Inlet.here ..).mp y
  have a := z.arrival b
  by_cases d : i<j
  · exact (no_repeat a h d (by omega) u v).elim
  have e : ¬j<i := fun q => no_repeat a h q l v u
  omega

theorem pivot_twice (z : Record f.toState t r o) (b : 2*(radius f:Int)+2<Bight.level r o) :
    (run f.toState (t-2)).pos=pivot r o ∧ Single f.toState (t-2) (pivot r o) := by
  have a := z.arrival b
  obtain ⟨n,q⟩ := Nat.le.dest a.late
  rw [Nat.add_comm] at q
  subst t
  obtain ⟨i,l,h⟩ := a.entry_credit
  exact ⟨(Inlet.here ..).mpr a.back_two.1,
    once z b (p:=(-1,-1)) (i:=i) (by decide) (by omega) ((Inlet.here ..).mpr h)⟩

structure Toll (s : State) (t : Nat) (r : Direction) (o : Point) : Prop where
  center : (run s (t-2)).pos=pivot r o
  onceBefore : Single s (t-2) (pivot r o)
  distinct : ∃ x, Need x ∧ place r o (cell x)≠pivot r o ∧
    Single s (t-2) (place r o (cell x))
  neighbor : ∀ i<t, (run s i).pos=place r o (-2,0) → i+4=t

theorem toll (h : ¬Quay.Direct f 2) :
    ∃ K : Nat, ∀ t r o, (K:Int)<Bight.level r o → Record f.toState t r o →
      Toll f.toState t r o := by
  obtain ⟨K,q⟩ := Sill.obstruction h
  refine ⟨K+2*radius f+2,?_⟩
  intro t r o l z
  have b : 2*(radius f:Int)+2<Bight.level r o := by omega
  obtain ⟨a,d⟩ := pivot_twice z b
  obtain ⟨u,x,w,i,v,p⟩ := q t r o (by omega) z
  have c : weight (cell x)= -2 := by simp only [cell,weight];omega
  refine ⟨a,d,⟨x,w,?_,once z b c v p⟩,u⟩
  intro e
  have y : cell x=((-1,-1):Point) := Buoy.place_inj e
  simp only [cell,Prod.mk.injEq] at y
  unfold Need at w;omega

#print axioms no_repeat
#print axioms once
#print axioms pivot_twice
#print axioms toll
end LangtonsAnt.Pigment.Cairn
