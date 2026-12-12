import StripLeakCuts

/-!
# Residence near five columns with arbitrary exterior excursions

The denominator-free bound pays for each queried exterior position
only once per symmetric pair of horizontal cuts.
-/

namespace LangtonsAnt.StripFive.Leak

open StripFour (traffic)

variable {X B : Int} {s : State} {n H : Nat}

private theorem shift (X B : Int) (s : State) (n k : Nat) :
    traffic X B s n (k+1) =
      (StripFour.word X (B+1) s n).length + traffic X (B+1) s n k := by
  induction k with
  | zero => simp [traffic]
  | succ k ih =>
    rw [traffic,ih,traffic]
    rw [show B+↑(k+1)+1 = B+1+(k:Int)+1 by omega]
    omega

private theorem join (X B : Int) (s : State) (n k l : Nat) :
    traffic X B s n (k+l) = traffic X B s n k + traffic X (B+(k:Int)) s n l := by
  induction l with
  | zero => simp [traffic]
  | succ l ih =>
    rw [←Nat.add_assoc,traffic,ih,traffic]
    rw [show B+↑(k+l)+1=B+(k:Int)+(l:Int)+1 by omega]
    omega

private theorem twins (X : Int)
    (hr : ∀ i, i≤n → B≤(run s i).pos.2 ∧ (run s i).pos.2≤B+(H:Int))
    (k : Nat) (hk : 2*k≤H) :
    traffic X B s n k + traffic X (B+H-k) s n k ≤
      12*(k*(k+1)) + 4*k + 22*(k * outside X s n) := by
  induction k with
  | zero => simp [traffic]
  | succ k ih =>
    have hi := ih (by omega)
    rw [Nat.mul_succ] at hi
    have he := pair X (Y:=B+(k:Int)+1) (Z:=B+H-k) (H:=k+1) (by omega)
      (s:=s) (n:=n) (by intro i hi; have := hr i hi; omega)
    rw [traffic,shift,show B+(H:Int)-↑(k+1)+1=B+H-k by omega]
    simp only [Nat.succ_mul,Nat.mul_succ]
    omega

theorem traffic_bound (X : Int)
    (hr : ∀ i, i≤n → B≤(run s i).pos.2 ∧ (run s i).pos.2≤B+(H:Int)) :
    traffic X B s n H ≤ 12*((H+1)*(H+1)/4) + 2*H + 11*(H * outside X s n) := by
  let k := H/2
  have ht := twins X hr k (by dsimp [k]; omega)
  rw [Nat.mul_succ] at ht
  have h : H=k+k ∨ H=k+(k+1) := by dsimp [k]; omega
  rcases h with he|he
  · rw [show B+(H:Int)-k=B+(k:Int) by omega] at ht
    rw [he,join]
    simp only [Nat.add_mul,Nat.mul_add,Nat.succ_mul,Nat.mul_succ]
    omega
  · have hc := pair X (Y:=B+(k:Int)+1) (Z:=B+(k:Int)+1) (H:=k+1) (Int.le_refl _)
      (s:=s) (n:=n) (by intro i hi; have := hr i hi; omega)
    rw [show B+(H:Int)-k=B+(k:Int)+1 by omega] at ht
    rw [he,join,shift]
    simp only [Nat.add_mul,Nat.mul_add,Nat.succ_mul,Nat.mul_succ]
    omega

theorem rectangle_moves (X : Int)
    (hr : ∀ i, i≤n → B≤(run s i).pos.2 ∧ (run s i).pos.2≤B+(H:Int)) :
    n ≤ 24*((H+1)*(H+1)/4) + 4*H + 1 + 22*(H * outside X s n) := by
  have ht := traffic_bound X hr
  have hc := StripFour.time_of_traffic X hr
  split at hc <;> omega

/-- H rows and n positions. Only the first n−1 positions are queried.
There are no horizontal restrictions on the path. -/
theorem robust (X : Int) (hH : 0<H)
    (hr : ∀ i, i<n → B≤(run s i).pos.2 ∧ (run s i).pos.2<B+(H:Int)) :
    n+2 ≤ 24*(H*H/4) + 4*H + 22*((H-1) * outside X s (n-1)) := by
  cases n with
  | zero => omega
  | succ n =>
    have he := rectangle_moves X (s:=s) (B:=B) (H:=H-1) (n:=n)
      (fun i hi => by have := hr i (by omega); omega)
    rw [Nat.sub_add_cancel hH] at he
    simp only [Nat.add_sub_cancel]
    omega

end LangtonsAnt.StripFive.Leak
