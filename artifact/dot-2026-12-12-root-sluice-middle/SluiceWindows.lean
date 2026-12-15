import SluiceTwoWay

/-!
# Quiet windows with a fixed observation offset

Let r>0. Within [a,a+n), cover one W-key of each quiet r-transition
subwindow, at a common offset k with 0≤k≤r. If d keys suffice,
then every d+r consecutive transitions carry at least one event.
All arbitrary dictionaries may be chosen after the window.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.TwoWay
open Lexicon (mark)

def Covers (s : State) (W a n r k : Nat) (D : List (List Bool)) :=
  ∀ i, i+r≤n → mark s W (a+i) r=0 → readSuffix s W (a+i+k)∈D

def fee (D : List (List Bool)) (r : Nat) := D.length+r

variable {s : State} {W a n r k i b j N : Nat} {D : List (List Bool)}

theorem zero (hz : mark s W a n=0) (hi : i≤n) : mark s W a i=0 := by
  have ht := Lexicon.mono s W a hi
  omega

theorem subzero (hz : mark s W a n=0) (hi : i+r≤n) : mark s W (a+i) r=0 := by
  have ht := zero hz hi
  rw [Lexicon.split] at ht
  omega

theorem slice (h : Covers s W a n r k D) (hi : i+b≤n) : Covers s W (a+i) b r k D := by
  intro j hj hz
  rw [Nat.add_assoc a i j] at hz ⊢
  exact h (i+j) (by omega) hz

theorem distinct (hW : 0<W) (ha : W≤a) (hz : mark s W a n=0) (hh : N+k≤n) :
    ((List.range (N+1)).map (fun i => readSuffix s W (a+i+k))).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ List.nodup_range
  intro i j hi hj hn he
  have h₁ := List.mem_range.mp hi
  have h₂ := List.mem_range.mp hj
  rw [Nat.add_assoc,Nat.add_assoc] at he
  have heq : Lexicon.label s W a (i+k)=Lexicon.label s W a (j+k) :=
    Prod.ext he ((zero hz (by omega : i+k≤n)).trans (zero hz (by omega : j+k≤n)).symm)
  exact hn (Nat.add_right_cancel (Lexicon.injective s hW ha heq))

theorem short (hW : 0<W) (ha : W≤a) (hk : k≤r) (h : Covers s W a n r k D)
    (hz : mark s W a n=0) : n<fee D r := by
  apply Classical.byContradiction
  intro hn
  unfold fee at hn
  have hs : (List.range (D.length+1)).map (fun i => readSuffix s W (a+i+k)) ⊆ D := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have hh := List.mem_range.mp hi
    exact h i (by omega) (subzero hz (by omega))
  have ht := (distinct hW ha hz (by omega : D.length+k≤n)).length_le_of_subset hs
  rw [List.length_map,List.length_range] at ht
  omega

theorem blocks (hW : 0<W) (ha : W≤a) (hk : k≤r) (h : Covers s W a n r k D)
    (hi : i*fee D r≤n) : i≤mark s W a (i*fee D r) := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [Nat.succ_mul] at hi ⊢
    have hi' := ih (by omega)
    have hc := slice h hi
    have hh : 0<mark s W (a+i*fee D r) (fee D r) := by
      apply Classical.byContradiction
      intro hx
      exact (Nat.lt_irrefl _) (short hW (by omega) hk hc (by omega))
    rw [Lexicon.split]
    omega

theorem dictionary (hW : 0<W) (ha : W≤a) (hk : k≤r) (h : Covers s W a n r k D) :
    ((n/fee D r : Nat) : Int) ≤ missCount s W a n+evictionCount s W a n := by
  have hi := Nat.div_mul_le_self n (fee D r)
  rw [←Lexicon.events]
  exact Int.ofNat_le.mpr (Nat.le_trans (blocks hW ha hk h hi) (Lexicon.mono s W a hi))

end LangtonsAnt.BlackCountBound.Sluice.TwoWay
