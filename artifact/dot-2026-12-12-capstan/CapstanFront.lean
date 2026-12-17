import CapstanSplit

/-!
# The open active projection of a finite crossing

A charged projection belongs to an original black site
actually visited before the first arrival at the upper
observation level. Our computable list also allows later
contacts in these interior columns.
-/
namespace LangtonsAnt.Foreland.Capstan
open Plimsoll
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

def front (s : State) (N : Nat) : List Int :=
  (((active s N).map Prod.fst).filter fun t =>
    decide (s.pos.1<t) && (List.range (N+1)).any fun i => decide (t<x s i)).eraseDups

theorem front_iff : U∈front s N ↔
    (∃ p∈active s N, p.1=U) ∧ s.pos.1<U ∧ ∃ i≤N, U<x s i := by
  simp only [front,List.mem_eraseDups,List.mem_filter,List.mem_map,Bool.and_eq_true,
    decide_eq_true_eq,List.any_eq_true,List.mem_range,Nat.lt_succ_iff]

theorem Rate.frontier (u : Rate b d) (m : i≤N) :
    b*(x s i-s.pos.1).toNat≤flux s s.pos.1 N + d*((front s N).length+1) := by
  by_cases h : s.pos.1<x s i
  · obtain ⟨j,_,l,e,w⟩ := first h (Int.le_refl (x s i))
    have a : Cover s j (front s N) := by
      intro k c g v
      exact front_iff.mpr ⟨⟨_,active_iff.mpr ⟨⟨k,by omega,rfl⟩,g⟩,rfl⟩,v,i,m,w k c⟩
    have z := u.cover a
    rw [e] at z
    have t := longer s s.pos.1 (Nat.le_trans l m)
    omega
  rw [show (x s i-s.pos.1).toNat=0 by omega,Nat.mul_zero]
  exact Nat.zero_le _

def back (s : State) := rotateState .south s

theorem reversed (s : State) (i : Nat) : x (back s) i= -x s i := by
  rw [x,back,rotate_run];rfl

def price (s : State) (N : Nat) := (front s N).length+(front (back s) N).length

theorem rear_iff : U∈front (back s) N ↔
    (∃ p∈active s N, -p.1=U) ∧ s.pos.1> -U ∧ ∃ i≤N, x s i< -U := by
  simp only [front_iff,reversed,show (back s).pos.1= -s.pos.1 by rfl]
  constructor
  · rintro ⟨⟨p,h,e⟩,v,i,l,y⟩
    obtain ⟨q,x,rfl⟩ := List.mem_map.mp (transported .south s N h)
    exact ⟨⟨q,x,e⟩,by omega,i,l,by omega⟩
  rintro ⟨⟨p,h,e⟩,v,i,l,y⟩
  exact ⟨⟨_,enters (r:=.south) h,e⟩,by omega,i,l,by omega⟩

#print axioms front_iff
#print axioms Rate.frontier
#print axioms reversed
#print axioms rear_iff
end LangtonsAnt.Foreland.Capstan
