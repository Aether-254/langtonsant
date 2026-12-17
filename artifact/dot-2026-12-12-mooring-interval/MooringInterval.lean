import MooringRails

/-!
# A constant-size test for the two-sided accounting

Equal discounts constrain only the pooled tariff. The two
strict discount orders impose the exact lower and upper
endpoints of the feasible credit interval.
-/
namespace LangtonsAnt.Foreland.Mooring
open Plimsoll Capstan
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

variable {r l f c : Nat}

theorem interval (h : i+j=c) :
    tariff r (i+1)+tariff l (j+1)≤f ↔
      tariff (r+l) (c+2)≤f ∧ demand r l f c≤i ∧ demand l r f c≤j := by
  have p : j+i=c := by omega
  rw [total_lines,cap,demand_iff h,demand_iff p]
  constructor
  · intro y
    refine ⟨?_,fun b d u e w z _ => y b d u e w z,?_⟩
    · intro b d v
      have t := y _ _ _ _ v v
      rw [Nat.mul_add,show c+2=i+1+(j+1) by omega,Nat.mul_add d]
      omega
    intro b d u e v w _
    have t := y _ _ _ _ w v
    omega
  rintro ⟨a,g,z⟩ b d u e v w
  by_cases t : e<d
  · exact g b d u e v w t
  by_cases y : d<e
  · have q := z _ _ _ _ w v y
    omega
  have he : e=d := by omega
  subst e
  have hu := v.slope w
  subst u
  have s := a _ _ v
  rw [Nat.mul_add,show c+2=i+1+(j+1) by omega,Nat.mul_add d] at s
  omega

def fits (r l f c : Nat) :=
  decide (tariff (r+l) (c+2)≤f ∧ demand r l f c+demand l r f c≤c)

theorem fit_iff :
    fits r l f c=true ↔ Allocation r l f c := by
  rw [fits,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b⟩
    let k := demand r l f c
    have p : k+(c-k)=c := by unfold k; omega
    exact ⟨_,_,p,(interval p).mpr ⟨a,Nat.le_refl _,by unfold k; omega⟩⟩
  rintro ⟨i,j,h,y⟩
  obtain ⟨a,u,v⟩ := (interval h).mp y
  exact ⟨a,by omega⟩

theorem specification :
    fits r l f c=true ↔ Witnesses r l f c :=
  fit_iff.trans allocation.symm

theorem monotone (v : fits r l f c=true) (h : c≤n) :
    fits r l f n=true :=
  fit_iff.mpr ((fit_iff.mp v).more h)

theorem pooled_insufficient :
    tariff (3+3) (1+2)=9 ∧ demand 3 3 9 1=1 ∧
    fits 3 3 9 1=false ∧ fits 3 3 10 1=true := by decide

#print axioms interval
#print axioms fit_iff
#print axioms specification
#print axioms monotone
#print axioms pooled_insufficient
end LangtonsAnt.Foreland.Mooring
