import DinghyTest
import MeltCost

/-!
# Exact prices from a list of first contacts

A schedule is not required to list its marks in any particular
temporal order. We use a sublist to retain precisely the marks
seen in the prefix and transport its minimum price back.
-/
namespace LangtonsAnt.Pigment.Dinghy
open Ledger Strata
open Skiff (FirstAt)
set_option maxHeartbeats 840000
variable {f g : FiniteState} {p : Point} {n j : Nat} {L : List (Point × Nat)}

theorem before_match (a : Match f g n) (h : FirstAt f j p) (l : j≤n) :
    FirstAt g j p := by
  refine ⟨(a.pose l).1.trans h.1,?_⟩
  intro i k
  rw [(a.pose (by omega : i≤n)).1]
  exact h.2 i k

theorem first_time (a : FirstAt f j p) : Seen f n p ↔ j<n := by
  constructor
  · rintro ⟨i,b,e⟩
    exact Nat.lt_of_le_of_lt (Nat.le_of_not_lt (fun m => a.2 _ m e)) b
  exact fun u => ⟨j,u,a.1⟩

structure Schedule (f : FiniteState) (L : List (Point × Nat)) : Prop where
  items : f.black=L.map Prod.fst
  distinct : f.black.Nodup
  all : ∀ z∈L, FirstAt f z.2 z.1

def prior (L : List (Point × Nat)) (n : Nat) :=
  (L.filter fun z => decide (z.2<n)).map Prod.fst

theorem Schedule.iff (a : Schedule f L) (n : Nat) (p : Point) :
    p∈prior L n ↔ p∈f.black ∧ Seen f n p := by
  rw [a.items,prior]
  constructor
  · intro m
    obtain ⟨z,l,rfl⟩ := List.mem_map.mp m
    obtain ⟨h,b⟩ := List.mem_filter.mp l
    exact ⟨List.mem_map.mpr ⟨_,h,rfl⟩,(first_time (a.all z h)).mpr (of_decide_eq_true b)⟩
  rintro ⟨l,h⟩
  obtain ⟨z,m,rfl⟩ := List.mem_map.mp l
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨m,decide_eq_true
    ((first_time (a.all _ m)).mp h)⟩,rfl⟩

theorem Schedule.cost (a : Schedule f L) (n : Nat) :
    price (trace f) n=(prior L n).length := by
  let g : FiniteState := {f with black:=prior L n}
  have w : Match f g n := by
    refine ⟨rfl,rfl,?_⟩
    apply (Fuse.cylinder (s:=g.toState) (t:=f.toState) rfl rfl).mpr
    intro i b
    apply decide_eq_decide.mpr
    exact (a.iff n _).trans (and_iff_left ⟨i,b,rfl⟩)
  have h : Covered g n := by
    intro p m
    obtain ⟨i,b,e⟩ := ((a.iff n p).mp m).2
    exact ⟨i,b,(w.pose (Nat.le_of_lt b)).1.trans e⟩
  have d : g.black.Nodup := by
    have u := a.distinct
    rw [a.items] at u
    exact u.sublist (List.filter_sublist.map Prod.fst)
  have v : word (trace f) n=word (trace g) n :=
    word_eq.mpr (fun i b => (w.reads i b).symm)
  rw [price,board,v]
  exact Melt.bill d h

theorem Schedule.full (a : Schedule f L) :
    Covered f n ↔ ∀ z∈L, z.2<n := by
  constructor
  · intro h z m
    apply (first_time (a.all z m)).mp
    apply h;rw [a.items]
    exact List.mem_map.mpr ⟨_,m,rfl⟩
  intro b p h
  rw [a.items] at h
  obtain ⟨z,m,rfl⟩ := List.mem_map.mp h
  exact (first_time (a.all z m)).mpr (b z m)

#print axioms before_match
#print axioms first_time
#print axioms Schedule.iff
#print axioms Schedule.cost
#print axioms Schedule.full
end LangtonsAnt.Pigment.Dinghy
