import FoldPatch

/-!
# Closing the numerical ledger

The full chronological signature, not just the translated seed, is
recovered from a positive-width closed patch. Thus a closed chain
of finite prospects automatically satisfies the untruncated FIFO
criterion at the specified starting list.
-/

namespace LangtonsAnt.FreshPieces.Fold
open DiagonalStrip EastExcursionReplay

inductive Prospects (F : Nat) : Nat → List Int → List Int → Int → Nat → Prop
  | nil {l} : Prospects F 0 l l 0 0
  | snoc {n l u r d e t q} : Prospects F n l u d t → prospect F u r e q=true →
      Prospects F (n+1) l r (d+e) (t+q)

variable {F n q k j : Nat} {l r : List Int} {d : Int}

theorem Patch.visits_late (h : Patch F n l l d q) (k j : Nat) :
    prior F l (k*(n:Int)) ++ visits (seed F l) (k*(n:Int)) (q*k+(j+1)) =
      (0::l).map (·+k*d) := by
  have hi (i : Nat) : 0≤(run (seed F l) i).pos.1 :=
    (h.tile.lift h.duration (Int.natCast_nonneg n) i).1
  induction k with
  | zero =>
    obtain ⟨hx,hd⟩ := seed_pose F l
    simp only [Int.natCast_zero,Int.zero_mul,Nat.mul_zero,Nat.zero_add,
      Int.add_zero,List.map_id']
    rw [visits_zero hd hx (by omega) (fun i _ => hi i)]
    exact past_zero h.fuel _ _ _
  | succ k ih =>
    have hy := Int.mul_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg n)
    rw [Int.natCast_succ,Int.add_mul,Int.add_mul,Int.one_mul,Int.one_mul,
      Nat.mul_succ,show q*k+q+(j+1)=q+(q*k+(j+1)) by omega,
      h.extend (fun i _ => hi i) _ hy,ih,List.map_map]
    apply List.map_congr_left
    intro y _
    simp only [Function.comp_def,Int.add_assoc]

theorem Patch.emits (h : Patch F n l l d q) (hk : (F:Int)≤k*(n:Int)) :
    Emits (seed F l) (k*(n:Int)) (k*d,l) := by
  refine ⟨q*k,?_⟩
  intro i hi
  have := h.fuel
  have := (seed_pose F l).1
  have hv := h.visits_late k (i-q*k)
  rw [show q*k+(i-q*k+1)=i+1 by omega,prior,past_off hk,List.nil_append,
    visits_entries,stamp_off (by omega),List.nil_append] at hv
  exact hv

theorem Patch.to_test (h : Patch F n l l d q) (hn : 0<n) : test (n,d) q l=true := by
  let k := F+q
  have hk : (k:Int)≤k*(n:Int) := by
    simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left
      (show (1:Int)≤(n:Int) by omega) (Int.natCast_nonneg k)
  have hp : Panel (seed F l) 0 q (n,d) (k*(n:Int)) := by
    refine ⟨h.highway,show 0<(n:Int) by omega,h.duration,?_⟩
    intro i hi
    have := x_le_xstart_add_time (seed F l) i
    have := h.fuel
    have := (seed_pose F l).1
    omega
  exact hp.emits_test (fun p hx => seed_white _ _ p (by omega)) (h.emits (by omega))

theorem Prospects.patch (h : Prospects F n l r d q) (hn : 0<n) :
    Patch F n l r d q := by
  induction h with
  | nil => omega
  | @snoc n l u r d e t q h g ih =>
    by_cases hz : n=0
    · subst n
      cases h
      simp only [Int.zero_add,Nat.zero_add]
      exact prospect_patch g
    exact (ih (by omega)).compose (prospect_patch g)

theorem Prospects.to_test (h : Prospects F n l l d q) (hn : 0<n) :
    test (n,d) q l=true := (h.patch hn).to_test hn

#print axioms Patch.emits
#print axioms Patch.to_test
#print axioms Prospects.patch
#print axioms Prospects.to_test

end LangtonsAnt.FreshPieces.Fold
