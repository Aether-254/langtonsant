import MooringRooks

/-!
# Endpoint saturation at maximal diagonal displacement

For 2r steps and endpoint displacement (r,−r),
a cap of r−1 active marks saturates both axes.
The arithmetic locks only use the endpoints.
-/
namespace LangtonsAnt.Foreland.Staircase
open Plimsoll Capstan Mooring
set_option maxHeartbeats 800000
variable {s : State} {r n j k : Nat} {p : Point}

def atEven (p : Point) (k : Nat) : Point := (p.1+k,p.2-k)
def atOdd (p : Point) (k : Nat) : Point := (p.1+k+1,p.2-k)

def Finish (s : State) (r : Nat) :=
  (run s (2*r)).pos=atEven s.pos r

theorem demand_lower (r : Nat) :
    r-1≤demand r 0 r (r-1) := by
  have q := over_iff.mp (show demand r 0 r (r-1)≤demand r 0 r (r-1) from Nat.le_refl _)
  have h := over_iff.mp (q 2 1 .two) 1 0 .one
  simp only [claim,show (0:Nat)<1 by decide,↓reduceIte,Nat.zero_mul,Nat.mul_zero,
    Nat.add_zero,Nat.sub_zero,Nat.div_one] at h
  omega

theorem demand_both (r : Nat) :
    demand r 0 r (r-1)=r-1 ∧ demand 0 r r (r-1)=0 := by
  have h : tariff r (r-1+1)+tariff 0 (0+1)≤r := by
    rw [show tariff 0 (0+1)=0 by decide,Nat.add_zero]
    by_cases z : r=0
    · subst r; decide
    rw [Nat.sub_add_cancel (show 1≤r by omega)]
    simp only [tariff,Nat.max_le]
    omega
  obtain ⟨_,g,w⟩ := (interval (show r-1+0=r-1 from rfl)).mp h
  exact ⟨Nat.le_antisymm g (demand_lower _),Nat.eq_zero_of_le_zero w⟩

theorem Finish.hlock (h : Finish s r) : WindowLock s (2*r) 0 (2*r) (r-1) := by
  unfold Finish at h
  unfold WindowLock Lock x
  rw [h,run_zero]
  dsimp only [atEven]
  rw [show (s.pos.1+(r:Int)-s.pos.1).toNat=r by omega,
    show (s.pos.1+(r:Int)-s.pos.1).natAbs=r by omega,
    show (s.pos.1-s.pos.1).toNat=0 by omega,
    show purse (2*r) r=r by unfold purse;omega]
  have y := demand_both r
  omega

theorem Finish.vlock (h : Finish s r) : VerticalLock s 0 (2*r) (2*r) (r-1) := by
  unfold Finish at h
  unfold VerticalLock Lock
  rw [h,run_zero]
  dsimp only [atEven]
  rw [show (s.pos.2-(s.pos.2-(r:Int))).toNat=r by omega,
    show (s.pos.2-(r:Int)-s.pos.2).natAbs=r by omega,
    show (s.pos.2-s.pos.2).toNat=0 by omega,
    show purse (2*r) r=r by unfold purse;omega]
  have y := demand_both r
  omega

theorem Finish.tight (h : Finish s r) (v : (active s (2*r)).length≤r-1) :
    (active s (2*r)).length=r-1 :=
  (lock_eq (Nat.le_refl _) (Nat.zero_le _) v h.hlock).2.2.2

theorem Finish.lower (h : Finish s r) : r-1≤(active s (2*r)).length := by
  by_cases v : (active s (2*r)).length≤r-1
  · exact Nat.le_of_eq (h.tight v).symm
  omega

theorem Finish.off_start (h : Finish s r) (v : (active s (2*r)).length≤r-1)
    (a : p∈active s (2*r)) : s.pos.1<p.1 ∧ p.2<s.pos.2 := by
  have e := interior (Nat.le_refl _) (Nat.zero_le _) v h.hlock a
  have y := vertical_interior (Nat.zero_le _) (Nat.le_refl _) v h.vlock a
  unfold Inner x at e
  rw [run_zero] at e y
  omega

#print axioms demand_lower
#print axioms demand_both
#print axioms Finish.hlock
#print axioms Finish.vlock
#print axioms Finish.tight
#print axioms Finish.lower
#print axioms Finish.off_start
end LangtonsAnt.Foreland.Staircase
