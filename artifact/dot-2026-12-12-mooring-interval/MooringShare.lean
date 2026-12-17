import MooringInverse
import MooringOptima

/-!
# Splitting a common allowance of interior cuts

A side may receive more credit than its width. Only
the cuts actually used count, and any surplus credits
are harmless.
-/
namespace LangtonsAnt.Foreland.Mooring
open Plimsoll Capstan
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

variable {r l f c m : Nat} {ds : List Nat}

theorem unused (q : Split r m ds) (g : m-1≤c) :
    tariff r (c+1)≤(ds.map fee).sum :=
  Nat.le_trans (more (by omega : m≤c+1)) ((minimum q.valid).2 ds q)

theorem with_credit (r c : Nat) :
    ∃ m ds, Split r m ds ∧ m-1≤c ∧ (ds.map fee).sum=tariff r (c+1) := by
  obtain ⟨m,ds,q,g,w⟩ := affordable.mpr (invert.mp (Nat.le_refl (tariff r (c+1))))
  exact ⟨m,ds,q,g,Nat.le_antisymm w (unused q g)⟩

def Witnesses (r l f c : Nat) :=
  ∃ m n ds ts, Split r m ds ∧ Split l n ts ∧
    (m-1)+(n-1)≤c ∧ (ds.map fee).sum+(ts.map fee).sum≤f

def Allocation (r l f c : Nat) :=
  ∃ i j, i+j=c ∧ tariff r (i+1)+tariff l (j+1)≤f

theorem allocation : Witnesses r l f c ↔ Allocation r l f c := by
  constructor
  · rintro ⟨m,n,ds,ts,p,q,h,y⟩
    exact ⟨m-1,c-(m-1),by omega,Nat.le_trans (Nat.add_le_add
      (unused p (Nat.le_refl _)) (unused q (by omega))) y⟩
  rintro ⟨i,j,h,p⟩
  obtain ⟨m,ds,w,e,a⟩ := with_credit r i
  obtain ⟨n,ts,v,u,t⟩ := with_credit l j
  exact ⟨m,n,ds,ts,w,v,by omega,by omega⟩

theorem Allocation.more (q : Allocation r l f c) (e : c≤m) :
    Allocation r l f m := by
  obtain ⟨a,b,ds,ts,v,w,h,p⟩ := allocation.mpr q
  exact allocation.mp ⟨a,b,ds,ts,v,w,Nat.le_trans h e,p⟩

theorem total_lines :
    tariff r (i+1)+tariff l (j+1)≤f ↔
      ∀ b d u e, Line b d → Line u e → b*r+u*l ≤ f+d*(i+1)+e*(j+1) := by
  constructor
  · intro t b d u e y z
    have a := cap.mp (Nat.le_refl (tariff r (i+1))) b d y
    have g := cap.mp (Nat.le_refl (tariff l (j+1))) u e z
    omega
  intro h
  obtain ⟨b,d,v,q⟩ := contact r (i+1) (Nat.succ_pos _)
  obtain ⟨u,e,w,p⟩ := contact l (j+1) (Nat.succ_pos _)
  have y := h _ _ _ _ v w
  omega

#print axioms unused
#print axioms with_credit
#print axioms allocation
#print axioms Allocation.more
#print axioms total_lines
end LangtonsAnt.Foreland.Mooring
