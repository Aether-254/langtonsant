import PrismTree

/-!
# Conservation along the read tree

Every nonnegative integer array satisfying the finite Pascal
identity on feasible ranks gives a conserved sum on each level.
-/
namespace LangtonsAnt.Pigment.Prism
open Strata Ledger Fuse Scribe Chronicle
set_option maxHeartbeats 0
variable {xs : List Bool} {b : Bool} {n m : Nat}

theorem update (a : xs∈tree n) (h : xs++[b]∈children xs) :
    span (xs++[b])=span xs+(if openBit xs then 1 else 0) ∧
    dark (xs++[b])=dark xs+(if openBit xs && b then 1 else 0) := by
  obtain ⟨s,e⟩ := tree_iff.mp (legal a h)
  rw [Gloss.tape_succ] at e
  obtain ⟨rfl,q⟩ := List.append_inj' e rfl
  obtain rfl := (List.cons.inj q).1
  rw [←Gloss.tape_succ,length,length,Chronicle.advance,ink,ink,loss]
  have f : openBit (tape s n)=fresh s n :=
    Bool.eq_iff_iff.mpr ((bit s n).trans fresh_iff.symm)
  rw [f]
  refine ⟨rfl,?_⟩
  have u : online s n≠readColor s n ↔ (fresh s n && readColor s n)=true := by
    rw [hit_iff,Hit,Bool.and_eq_true,fresh_iff]
    exact and_congr_right (fun a => by rw [a.untoggled])
  by_cases y : online s n=readColor s n
  · rw [ite_eq_left y,ite_eq_right (fun z => u.mpr z y)]
  rw [ite_eq_right y,ite_eq_left (u.mp y)]

abbrev Array2 := Nat → Nat → Nat

def Law (m : Nat) (F : Array2) : Prop :=
  ∀ r d, r<m → d≤r → F r d=F (r+1) d+F (r+1) (d+1)

def atWord (F : Array2) (xs : List Bool) := F (span xs) (dark xs)

def mass (F : Array2) (n : Nat) := ((tree n).map (atWord F)).sum

variable {F : Array2}

theorem local_sum (g : Law m F) (t : n<m) (a : xs∈tree n) :
    ((children xs).map (atWord F)).sum=atWord F xs := by
  have j := limits a
  by_cases f : openBit xs=true
  · have u := update a (b:=false) (by simp [children,f])
    have v := update a (b:=true) (by simp [children,f])
    simp only [f] at u v
    simp [children,f,atWord,u.1,u.2,v.1,v.2]
    exact (g _ _ (Nat.lt_of_le_of_lt j.2 t) j.1).symm
  have e : openBit xs=false := Bool.eq_false_iff.mpr f
  have u := update a (b:=guess xs) (by simp [children,e])
  simp [children,e,atWord,u.1,u.2]

theorem reorder {α : Type} {ls ts : List α} (w : α → Nat) (p : ls.Perm ts) :
    (ls.map w).sum=(ts.map w).sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap x y l => simp [Nat.add_left_comm]
  | trans _ _ ih ik => exact ih.trans ik

theorem distribute (g : Law m F) (t : n<m) (ls : List (List Bool)) (a : ls⊆tree n) :
    ((ls.flatMap children).map (atWord F)).sum=(ls.map (atWord F)).sum := by
  induction ls with
  | nil => rfl
  | cons xs ls ih =>
    have e := local_sum g t (a (List.mem_cons_self ..))
    have b := ih (fun _ u => a (List.mem_cons_of_mem _ u))
    rw [List.flatMap_cons,List.map_append,List.sum_append,e,b,List.map_cons,List.sum_cons]

theorem conserve (g : Law m F) (l : n≤m) : mass F n=F 0 0 := by
  induction n with
  | zero =>
    have u : tree 0=[[]] := rfl
    rw [mass,u,List.map_singleton,List.sum_singleton]
    rfl
  | succ n ih =>
    unfold mass
    rw [←reorder (atWord F) (level n),distribute g l _ (fun _ u => u)]
    exact ih (by omega)

#print axioms update
#print axioms local_sum
#print axioms reorder
#print axioms distribute
#print axioms conserve
end LangtonsAnt.Pigment.Prism
