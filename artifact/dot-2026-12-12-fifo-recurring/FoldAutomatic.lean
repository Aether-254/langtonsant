import FoldRecurring

/-!
# Automatic restrictions on every successful input

The unrestricted executable test has no height cap, parity test or
arithmetic traffic filter. Recurrence makes its lists subject to the
same restrictions as actual chronological signatures. In particular
the height filter is redundant when checking one supplied list.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay DiagonalStrip

variable {s : State} {v : Point} {P n k c : Nat} {l : List Int} {X Y : Int}

theorem test_count (ht : test v P l=true) (hk : (P:Int)≤(k:Int)*v.1)
    (hn : P*k≤n) : eastCount (seed P l) n ((k:Int)*v.1)=l.length+1 := by
  have he := congrArg List.length (test_recurs ht hk hn)
  rw [List.length_map,List.length_map,List.length_cons] at he
  exact he

theorem test_panel (ht : test v P l=true) (hk : (P:Int)<(k:Int)*v.1) :
    Panel (seed P l) 0 P v ((k:Int)*v.1) := by
  obtain ⟨hm,hp⟩ := test_positive ht
  refine ⟨test_highway ht,hm,hp,?_⟩
  intro j hj
  have := x_le_xstart_add_time (seed P l) j
  have := (seed_pose P l).1
  omega

private theorem deep (hm : 0<v.1) (P : Nat) (K : Int) :
    ∃ k : Nat, (P:Int)<(k:Int)*v.1 ∧ K≤(k:Int)*v.1 := by
  let k := P+K.toNat+1
  have he := Int.mul_le_mul_of_nonneg_left (show 1≤v.1 from hm) (Int.natCast_nonneg k)
  rw [Int.mul_one] at he
  exact ⟨k,by dsimp [k] at *;omega,by dsimp [k] at *;omega⟩

theorem test_palette (ht : test v P l=true) :
    ∀ x, x∈0::l → ∀ y, y∈0::l → x-y∈alphabet v P := by
  obtain ⟨k,hk,_⟩ := deep (test_positive ht).1 P 0
  have hp := test_panel ht hk
  have he := test_recurs ht (Int.le_of_lt hk) (Nat.le_refl _)
  have hu (x : Int) (hx : x∈0::l) :
      ∃ i, Crossing ((k:Int)*v.1) (seed P l) i ∧ row (seed P l) i=x+(k:Int)*v.2 := by
    have hh := List.mem_map_of_mem (f:=fun y => y+(k:Int)*v.2) hx
    rw [←he] at hh
    obtain ⟨i,hi,hx'⟩ := List.mem_map.mp hh
    exact ⟨i,(mem_eastEntries.mp hi).2,hx'⟩
  intro x hx y hy
  obtain ⟨i,hi,he₁⟩ := hu x hx
  obtain ⟨j,hj,he₂⟩ := hu y hy
  have hh := hp.in_alphabet hi hj
  rw [he₁,he₂,show x+(k:Int)*v.2-(y+(k:Int)*v.2)=x-y by omega] at hh
  exact hh

theorem accepts_iff : accepts v P l=true ↔ l.length≤bound v P ∧ test v P l=true := by
  rw [accepts,Bool.and_eq_true,admissible_iff]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,test_palette h.2⟩,h.2⟩⟩

/-- Exact phase data at an arbitrarily distant panel of the seed. -/
theorem test_mass (ht : test v P l=true) (K : Int) :
    ∃ X n, K≤X ∧ eastCount (seed P l) n X=l.length+1 ∧
      4*ledger (seed P l) X n v.1.toNat=P+2*v.1.toNat ∧
      ∀ Y, Y<X+v.1 → ∀ N, eastCount (seed P l) N Y≤eastCount (seed P l) n Y := by
  obtain ⟨k,hk,hK⟩ := deep (test_positive ht).1 P K
  have hp := test_panel ht hk
  obtain ⟨e,hl⟩ := hp.last
  have hm := hp.advance
  refine ⟨_,_,hK,?_,hp.ledger_mass hl,fun Y hy => hp.count_bound hl hy⟩
  let t := e+1+P
  let N := P*k+t
  have hh := hp.count_bound (Y:=(k:Int)*v.1) hl (by omega) N
  have hn := test_count ht (Int.le_of_lt hk) (show P*k≤N by dsimp [N];omega)
  obtain ⟨u,he⟩ := entries_tail (s:=seed P l) (X:=(k:Int)*v.1)
    (show e+1+P≤N by dsimp [N,t];omega)
  rw [eastCount,he,List.length_append] at hn
  rw [eastCount,eastCount,he,List.length_append] at hh
  unfold eastCount
  omega

private theorem ledger_floor (hm : 0<k)
    (h : ∀ j : Nat, 0<j → j<k → c≤eastCount s n (X+j)) :
    eastCount s n X+(k-1)*c ≤ ledger s X n k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hz : k=0
    · simp [hz,ledger]
    have hl := ih (by omega) (fun j hj hj' => h j hj (by omega))
    have hu := h k (by omega) (by omega)
    rw [ledger,show k+1-1=(k-1)+1 by omega,Nat.succ_mul]
    omega

/-- Any eventual traffic floor at the other cuts tightens the length
bound for the unfettered input, even if it is not a minimum residue. -/
theorem test_floor (ht : test v P l=true) {K : Int}
    (hc : ∀ Y, K≤Y → ∃ N, c≤eastCount (seed P l) N Y) :
    4*(l.length+1+(v.1.toNat-1)*c)≤P+2*v.1.toNat := by
  have hm := (test_positive ht).1
  obtain ⟨X,n,hX,he,hg,hmax⟩ := test_mass ht K
  have hu (j : Nat) (_ : 0<j) (hj : j<v.1.toNat) : c≤eastCount (seed P l) n (X+j) := by
    obtain ⟨N,hN⟩ := hc (X+j) (by omega)
    exact Nat.le_trans hN (hmax _ (by omega) N)
  have hl := ledger_floor (by omega) hu
  omega

theorem test_length (ht : test v P l=true) :
    4*l.length+2*v.1.toNat≤P := by
  have hm := (test_positive ht).1
  have hx := (seed_pose P l).1
  have hc (Y : Int) (hy : (P:Int)+1≤Y) : ∃ N, 1≤eastCount (seed P l) N Y := by
    have hp : Panel (seed P l) 0 P v Y := by
      refine ⟨test_highway ht,hm,(test_positive ht).2,?_⟩
      intro j hj
      have := x_le_xstart_add_time (seed P l) j
      omega
    obtain ⟨e,hl⟩ := hp.last
    refine ⟨e+1,?_⟩
    rw [eastCount,entries_enter hl.1,List.length_append,List.length_singleton]
    omega
  have := test_floor ht hc
  rw [Nat.mul_one] at this
  omega

theorem test_one_exact (ht : test v P l=true) (hm : v.1=1) :
    4*l.length+2=P := by
  obtain ⟨X,n,_,he,hg,_⟩ := test_mass ht 0
  rw [hm,show (1:Int).toNat=1 by rfl,ledger,ledger,Int.natCast_zero,Int.add_zero,he] at hg
  omega

#print axioms test_palette
#print axioms accepts_iff
#print axioms test_mass
#print axioms test_floor
#print axioms test_length
#print axioms test_one_exact

end LangtonsAnt.FreshPieces.Fold
