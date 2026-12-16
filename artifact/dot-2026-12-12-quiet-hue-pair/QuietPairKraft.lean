import QuietPairWeight
import PrismWeights

/-!
# Summing discovery-weighted prices

The Prism Kraft sum assigns weight 2^(n−span) to each physical
read word, summing to 2^n. Reflection takes exactly half when
n>0. A finite maximum avoids extracting a real square root.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HuePair
open Pigment
open Pigment.Prism (span tree)
open HueMarks (Word)

def share (n : Nat) (w : Word) := 2^(n-span w)

def multiplier (n : Nat) := if n=0 then 1 else 2

def peak (k : Nat) : List Word → Nat
  | [] => 0
  | w::D => max (2^span w*charge k w) (peak k D)

theorem balanced {n : Nat} (hn : 0<n) :
    ((HueMirror.tint n true).map (share n)).sum=
      ((HueMirror.tint n false).map (share n)).sum := by
  rw [←Prism.reorder (share n) (HueMirror.paired hn),List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  simp only [Function.comp_apply,share,HueMirror.reflected_span (HueMirror.selected.mp hw).1]

theorem kraft (n : Nat) :
    multiplier n*((HueMirror.tint n false).map (share n)).sum=2^n := by
  by_cases hn : 0<n
  · have hh : ((tree n).map (share n)).sum=2^n := Prism.kraft n
    rw [←Prism.reorder _ (HueMirror.parted n),List.map_append,List.sum_append,
      balanced hn] at hh
    rw [multiplier,ite_eq_right (by omega : n≠0),Nat.two_mul]
    exact hh
  rw [show n=0 by omega]
  rfl

variable {n : Nat} {D : List Word}

theorem peak_price (h : D⊆tree n) (k : Nat) : 7^n*(peak k D)^2≤16^n*7^k := by
  induction D with
  | nil => simp [peak]
  | cons w D ih =>
    have hh := local_price (h (List.mem_cons_self ..)) k
    have ht := ih (fun {_} hw => h (List.mem_cons_of_mem _ hw))
    rw [peak]
    by_cases he : 2^span w*charge k w≤peak k D
    · rw [Nat.max_eq_right he]
      exact ht
    rw [Nat.max_eq_left (by omega)]
    exact hh

theorem gathering (h : D⊆tree n) (k : Nat) :
    2^n*(D.map (charge k)).sum≤(D.map (share n)).sum*peak k D := by
  induction D with
  | nil => simp
  | cons w D ih =>
    have hh := (Prism.limits (h (List.mem_cons_self ..))).2
    have ht := ih (fun {_} hw => h (List.mem_cons_of_mem _ hw))
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.mul_add,Nat.add_mul,peak]
    apply Nat.add_le_add
    · calc
        _ = share n w*(2^span w*charge k w) := by
          rw [share,←Nat.mul_assoc,←Nat.pow_add,Nat.sub_add_cancel hh]
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_max_left _ _)
    exact Nat.le_trans ht (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))

theorem ceiling (n k : Nat) :
    multiplier n*size n k≤peak k (HueMirror.tint n false) := by
  have hh := gathering (n:=n) (D:=HueMirror.tint n false)
    (fun {_} hw => (HueMirror.selected.mp hw).1) k
  apply Nat.le_of_mul_le_mul_left (c:=2^n) _ (Nat.pow_pos (by decide))
  rw [price,Nat.mul_left_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ hh) (Nat.le_of_eq (by
    rw [←Nat.mul_assoc,kraft]))

theorem two_endpoint (n k : Nat) :
    7^n*(multiplier n*size n k)^2≤16^n*7^k :=
  Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ceiling n k) _))
    (peak_price (fun {_} hw => (HueMirror.selected.mp hw).1) k)

end LangtonsAnt.BlackCountBound.Sluice.HuePair
