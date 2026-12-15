import ChronicleTopology

/-!
# Discovery weight is exactly the minimum initial black count

The first n physical reads expose precisely the ones among the
corresponding discovery prefix. This statement includes infinite
initial boards; the cost minimizes over *all* realizations.
-/
namespace LangtonsAnt.Pigment.Chronicle
open Strata Ledger Fuse Scribe
set_option maxHeartbeats 0
variable {s t : State} {x z : Stream} {C n k : Nat}

def charge (z : Stream) (n : Nat) := (word z n).count true

def Budget (z : Stream) (C : Nat) := ∀ n, charge z n≤C

def Weight (z : Stream) (C : Nat) := Budget z C ∧ ∃ n, charge z n=C

theorem cost_same (a : Same s t n) : loss online s n=loss online t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have p : Same s t n := fun i u => a i (by omega)
    rw [loss,loss,ih p,a n (Nat.lt_succ_self _),online,online,tape_eq.mpr p]

theorem cost (s : State) (n : Nat) : price (readColor s) n=loss online s n := by
  let f := board (readColor s) n
  have a : Same f.toState s n := actual s n
  have e := realized f n
  rw [tape_eq.mpr a,cost_same a] at e
  exact e

theorem charge_step (z : Stream) (n : Nat) :
    charge z (n+1)=charge z n+if z n then 1 else 0 := by
  cases e : z n <;> simp [charge,word,List.range_succ,List.count_append,e]

theorem forced_cost (a : Follows s z) (n : Nat) :
    loss online s n=charge z (total s n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [loss,ih,advance]
    by_cases h : fresh s n=true
    · rw [ite_eq_left h]
      have u := fresh_iff.mp h
      have e : online s n≠readColor s n ↔ z (total s n)=true := by
        rw [hit_iff,Hit,and_iff_right u,original.mp a n u]
      rw [charge_step]
      by_cases b : online s n=readColor s n
      · have y := Bool.eq_false_iff.mpr (fun g => e.mpr g b)
        simp [b,y]
      simp [b,e.mp b]
    rw [ite_eq_right h]
    have f := forced (fun v : First s n => h (fresh_iff.mpr v))
    simp [f]

theorem price_formula (a : Physical x) (n : Nat) :
    price x n=charge (unpack x) (size x n) := by
  obtain ⟨s,rfl⟩ := a
  rw [size_actual,cost,forced_cost (reads s)]

theorem supplied (a : Physical x) (i : Nat) : ∃ n, size x n=i := by
  obtain ⟨s,rfl⟩ := a
  obtain ⟨j,_,u⟩ := occurs s i
  exact ⟨j,(size_actual _ _).trans u⟩

theorem cap_iff (h : Physical x) : Cap C x ↔ Budget (unpack x) C := by
  constructor
  · intro g i
    obtain ⟨n,t⟩ := supplied h i
    have p := (by_prefix.mp g n).realize.2.1
    rwa [price_formula h,t] at p
  intro g
  apply by_prefix.mpr
  intro n
  apply local_cap.mpr
  refine ⟨trace (board x n),⟨board x n,?_,rfl⟩,physical_iff.mp h n⟩
  change price x n≤_
  rw [price_formula h]
  exact g _

theorem minimal_iff (h : Physical x) :
    Minimal C x ↔ Weight (unpack x) C := by
  constructor
  · intro a
    obtain ⟨n,v⟩ := exposed a
    exact ⟨(cap_iff h).mp a.1,_,(price_formula h n).symm.trans v⟩
  rintro ⟨u,n,e⟩
  refine ⟨(cap_iff h).mpr u,?_⟩
  intro d l g
  have p := (cap_iff h).mp g n
  omega

theorem minimum (z : Stream) (C : Nat) :
    Minimal C (expand z) ↔ Weight z C := by
  rw [minimal_iff (physical z),split]

#print axioms cost
#print axioms forced_cost
#print axioms price_formula
#print axioms supplied
#print axioms cap_iff
#print axioms minimal_iff
#print axioms minimum
end LangtonsAnt.Pigment.Chronicle
