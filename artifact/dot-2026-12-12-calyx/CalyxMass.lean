import CalyxFan

/-!
# A positive weight bound for locally compatible histories
-/
namespace LangtonsAnt.Pigment.Calyx.Net
set_option maxHeartbeats 1000000
variable {ι : Type} (t : Net ι) {n m p q C : Nat}

def weight : Option ι → Nat
  | none => 0
  | some i => t.price i

def Affords (p q : Nat) (i : ι) :=
  q*(t.weight (t.go i false)+t.weight (t.go i true))≤t.price i*p

theorem transfer (rate : ∀ i, t.Affords p q i) (i : ι) (c : Bool) :
    q*(t.weight (t.go i (c != false))+t.weight (t.go i (c != true)))≤
      t.price i*p := by
  cases c
  · exact rate i
  rw [Nat.add_comm]
  exact rate i

theorem bound (init : ∀ i, m≤t.price i) (rate : ∀ i, t.Affords p q i)
    (n : Nat) (i : ι) (c : Bool) :
    m*q^n*(t.fans n i c).length≤t.price i*p^n := by
  induction n generalizing i c with
  | zero => simp [fans,init]
  | succ n ih =>
    have side_bound (u : Option ι) (b : Bool) :
        m*q^n*(side u b (t.fans n)).length≤t.weight u*p^n := by
      cases u with
      | none => simp [side]
      | some j => rw [side,List.length_map];exact ih _ _
    let f := t.go i (c != false)
    let g := t.go i (c != true)
    have x := Nat.add_le_add (side_bound f false) (side_bound g true)
    rw [←Nat.mul_add,←Nat.add_mul] at x
    rw [fans,List.length_append,Nat.pow_succ,Nat.pow_succ]
    calc
      _ = q*(m*q^n*((side f false (t.fans n)).length+
          (side g true (t.fans n)).length)) := by unfold f g;ac_rfl
      _ ≤ q*((t.weight f + t.weight g)*p^n) := Nat.mul_le_mul_left _ x
      _ = q*(t.weight f + t.weight g)*p^n := (Nat.mul_assoc ..).symm
      _ ≤ (t.price i*p)*p^n := Nat.mul_le_mul_right _ (t.transfer rate i c)
      _ = _ := by ac_rfl

theorem estimate (pos : 0<m) (init : ∀ i, m≤t.price i)
    (rate : ∀ i, t.Affords p q i) (unit : 1≤C)
    (first : q*(t.price t.start+t.price t.start)≤m*C*p) (n : Nat) :
    q^n*(t.full n).length≤C*p^n := by
  cases n with
  | zero => simpa [full]
  | succ n =>
    have x := Nat.add_le_add (t.bound init rate n t.start false)
      (t.bound init rate n t.start true)
    rw [←Nat.mul_add,←Nat.add_mul] at x
    rw [full,List.length_append,List.length_map,List.length_map,Nat.pow_succ,Nat.pow_succ]
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ = q*(m*q^n*((t.fans n t.start false).length+
          (t.fans n t.start true).length)) := by ac_rfl
      _ ≤ q*((t.price t.start+t.price t.start)*p^n) := Nat.mul_le_mul_left _ x
      _ = q*(t.price t.start+t.price t.start)*p^n := (Nat.mul_assoc ..).symm
      _ ≤ m*C*p*p^n := Nat.mul_le_mul_right _ first
      _ = _ := by ac_rfl

#print axioms transfer
#print axioms bound
#print axioms estimate
end LangtonsAnt.Pigment.Calyx.Net
