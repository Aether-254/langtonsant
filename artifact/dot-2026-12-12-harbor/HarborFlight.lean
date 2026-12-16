import HarborTest

/-!
# The first proposed edit is queried at T+3, the second at T+36

T denotes the black pivot query. The original reads are preserved
through T+2 inclusive, not just before the pivot.
-/
namespace LangtonsAnt.Pigment.Harbor
open Palette Ledger
open Bight (view depart shifted bounded absent)
open Buoy (place place_inj)
open Sill (Hinge)
set_option maxHeartbeats 830000
variable {f g : FiniteState} {r : Direction} {o p : Point} {T i R N k : Nat}

def First (g : FiniteState) (n : Nat) (p : Point) :=
  (run g.toState n).pos=p ∧ ∀ i<n, (run g.toState i).pos≠p

theorem Probe.clock (a : Probe) (e : Echo g T r o) :
    ∃ v, DiagonalDrift v ∧ HighwayFrom g.toState (T+993) 104 v ∧
      StandardHighwayFrom g.toState (T+1095) v := by
  apply Keel.clocked
  intro j
  have p := a.anchor.2.2 j
  have u := e (993+j+1) (993+j) (by omega)
  rw [view,normalize_readColor] at u
  unfold readColor at p u ⊢
  rw [←run_add] at p u
  rw [←run_add,Nat.add_assoc]
  exact u.trans p

theorem location (z : Hinge f T r o) (e : Echo (add f r o) T r o) (k : Nat) :
    (run (add f r o).toState (T+k)).pos=place r o (run starter.toState k).pos := by
  rw [depart r o (add f r o).toState T k,
    (Fuse.route (copied z).1 (copied z).2 (e k)).1]

theorem first (z : Hinge f T r o) (e : Echo (add f r o) T r o)
    (m : p∈pair) (x : (run starter.toState k).pos=p)
    (u : ∀ i<k, (run starter.toState i).pos≠p) :
    First (add f r o) (T+k) (place r o p) := by
  refine ⟨by rw [location z e,x],?_⟩
  intro j b y
  by_cases l : j<T
  · rw [((same z).pose (Nat.le_of_lt l)).1] at y
    have v := z.past j l
    rw [y] at v
    exact Int.not_lt_of_ge v (beyond (here.mpr m))
  obtain ⟨i,rfl⟩ := Nat.le.dest (Nat.le_of_not_lt l)
  rw [location z e] at y
  exact u i (by omega) (place_inj y)

theorem Probe.contacts (a : Probe) (z : Hinge f T r o)
    (e : Echo (add f r o) T r o) :
    First (add f r o) (T+3) (place r o (1,0)) ∧
    First (add f r o) (T+36) (place r o (2,4)) :=
  ⟨first z e (by decide) a.marks.1 a.marks.2.2.1,
   first z e (by decide) a.marks.2.1 a.marks.2.2.2⟩

theorem Probe.preserved (a : Probe) (z : Hinge f T r o)
    (e : Echo (add f r o) T r o) : Match f (add f r o) (T+3) := by
  have v := a.contacts z e
  have b : Fuse.Same f.toState (add f r o).toState (T+3) := by
    apply (Fuse.cylinder (s:=f.toState) (t:=(add f r o).toState) rfl rfl).mpr
    intro i l
    symm
    apply decide_eq_decide.mpr
    rw [add,List.mem_append]
    apply or_iff_left_of_imp
    intro m
    obtain ⟨p,h,k⟩ := List.mem_map.mp m
    simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact (v.1.2 i l k.symm).elim
    exact (v.2.2 i (by omega) k.symm).elim
  exact ⟨rfl,rfl,fun i l => (b i l).symm⟩

theorem Probe.changed (a : Probe) (z : Hinge f T r o) (e : Echo (add f r o) T r o)
    (b : 2*(radius f:Int)<Bight.level r o) :
    readColor f.toState (T+3)=false ∧ readColor (add f r o).toState (T+3)=true := by
  have v := (a.contacts z e).1
  have m := a.preserved z e
  have p := ((m.pose (Nat.le_refl _)).1.symm).trans v.1
  have y : place r o (1,0)∈patch r o := here.mpr (by decide)
  rw [readColor,readColor,p,v.1,board_unchanged_of_avoids,
    board_unchanged_of_avoids (add f r o).toState _ _ v.2]
  · exact ⟨decide_eq_false (absent b (Int.le_of_lt (beyond y))),
      decide_eq_true (List.mem_append_right _ y)⟩
  intro i l
  rw [←(m.pose (Nat.le_of_lt l)).1]
  exact v.2 i l

theorem Probe.extension (a : Probe) (z : Hinge f T r o) (e : Echo (add f r o) T r o)
    (b : 2*(radius f:Int)<Bight.level r o) (n : N≤T+3) (u : 2*(R:Int)≤Bight.level r o) :
    Dock.Extension f (add f r o) N R 2 := by
  obtain ⟨v,d,_,s⟩ := a.clock e
  refine ⟨⟨patch r o,rfl,rfl,unique ..,?_⟩,
    by simp [add,patch,pair],distinct b,
    ⟨rfl,rfl,shorten (a.preserved z e).reads n⟩,⟨_,v,d,s⟩⟩
  intro p h
  refine ⟨absent b (Int.le_of_lt (beyond h)),outer h u,?_⟩
  obtain ⟨q,y,rfl⟩ := List.mem_map.mp h
  simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at y
  rcases y with rfl|rfl
  · exact ⟨T+3,by omega,(a.contacts z e).1.1⟩
  exact ⟨T+36,by omega,(a.contacts z e).2.1⟩

#print axioms Probe.clock
#print axioms location
#print axioms first
#print axioms Probe.contacts
#print axioms Probe.preserved
#print axioms Probe.changed
#print axioms Probe.extension
end LangtonsAnt.Pigment.Harbor
