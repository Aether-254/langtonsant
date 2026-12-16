import BasinOctOffer
import BasinScreenReport

/-!
# Eight-rate block offers on the translating quotient

A sufficiently late physical column is chosen anew for every
residue. The same balance function of the cyclic label is used at
all columns of that block, including when there are fewer residues
than columns. The greedy cycle theorem accounts for the wrap.
-/
namespace LangtonsAnt.Basin.Oct
open Screen Spray Ripple.Fibre

def reserve (s : State) (P : Nat) (v : Point) :=
  Screen.bank s P v 2 ++ cards v.1 (residues s P v) 12

def price (m : Int) (xs : List Int) := Screen.cost m xs 2+(shadow m xs 12).length

variable {s : State} {P T K : Nat} {v : Point} {X : Int}

theorem reserve_size (s : State) (P : Nat) (v : Point) :
    (reserve s P v).length=(rankZeroReps P (readColor s)).length+
      price v.1 (residues s P v) := by
  simp only [reserve,List.length_append,bank_size,cards,List.length_map,price,Nat.add_assoc]

theorem shifted (f g : Int → Nat) (X Z : Int) (n : Nat)
    (h : ∀ j : Nat, j<n → f (X+j)=g (Z+j)) : cash f X n=cash g Z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cash,cash,ih (fun j hj => h j (by omega)),h n (by omega)]

theorem Checked.transfer (a : Checked) (h : HighwayFrom s 0 P v)
    (hp : 0<P) (hv : 0<v.1) (x : Int) :
    Pays (fun c => bill (reserve s P v) (c%v.1)) x := by
  obtain ⟨X,hx,hm⟩ := select (s.pos.1+1+(2*P*P:Nat)) hv
    (Int.emod_nonneg x (by omega)) (Int.emod_lt_of_pos x hv)
  let n := (X+12-s.pos.1).toNat
  have he : X+12≤(run s (P*n)).pos.1 := by
    have := step_bound h hv n
    unfold n at *
    omega
  let f := fun z : Int => bill (labels s P v) (z%v.1)
  let g := fun (z : Int) (w : Nat) => bill (cards v.1 (residues s P v) w) (z%v.1)
  have ho : Offers s (P*n) X f g := by
    intro z hz
    apply Screen.offer h hp hv
    intro i hi
    have := prefix_bound s i
    omega
  obtain ⟨r,hr,hr',hc⟩ := ho.deep a (by omega) he
  refine ⟨r,hr,hr',?_⟩
  suffices heq : cash (booked f g) X r=cash (fun c => bill (reserve s P v) (c%v.1)) x r by
    rwa [←heq]
  apply shifted
  intro j _
  have hh : (X+j)%v.1=(x+j)%v.1 := by rw [Int.add_emod,hm,←Int.add_emod]
  simp only [booked,f,g,reserve,bill_append,bank_bill,hh]

theorem Checked.east (a : Checked) (h : HighwayFrom s 0 P v)
    (hp : 0<P) (hv : 0<v.1) :
    8*v.1.natAbs≤(rankZeroReps P (readColor s)).length+
      price v.1 (residues s P v) := by
  rw [←reserve_size]
  let f := fun x : Int => bill (reserve s P v) (x%v.1)
  have ht : ∀ x : Int, f (x+v.1.natAbs)=f x := by
    intro x
    unfold f
    rw [show (v.1.natAbs:Int)=v.1 by omega,Int.add_emod_right]
  have hz := circle f v.1.natAbs ht (a.transfer h hp hv)
  have hh : cash f 0 v.1.natAbs=cash (bill (reserve s P v)) 0 v.1.natAbs := by
    apply shifted
    intro j hj
    unfold f
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hh,cash_value] at hz
  exact Nat.le_trans hz (money_le _ _ _)

theorem Checked.exact_cost (a : Checked) (h : HighwayFrom s T P v)
    (hp : 0<P) (hk : Grows (volume s) P K) :
    8*peak v≤K+price (peak v) (mask s T P v) := by
  by_cases hz : peak v=0
  · rw [hz,Nat.mul_zero];exact Nat.zero_le _
  rw [←(occupied h hp).mp hk]
  have hh := a.east ((onset h).rotate (facing v)) hp (by rw [face];omega)
  rw [face,show readColor (rotateState (facing v) (run s T))=readColor (run s T) from
    funext (rotate_readColor _ _)] at hh
  rw [mask,ite_eq_right hz]
  simpa using hh

end LangtonsAnt.Basin.Oct
