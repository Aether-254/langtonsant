import QuietXorLedger

/-!
# Arbitrary-board quadratic XOR area in a crossed band

For the K stripes immediately behind the head no freshness is
needed. The shorter window gives 4K(K+1); the larger one gives
4K(K+3) less eight per mixed two-change stripe. This is charged
only on the fixed subset of sites already different at time n.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.XorArea
open Loans (Cross axis sign)
open BoardTrace (coord)
open HueArea (count)
open Tubes (area lanes)

def crossed (s : State) (b up : Bool) (n K : Nat) := axis s b up 0+(K:Int)<axis s b up n
def focus (s : State) (b up : Bool) (n K : Nat) := points s b n (lanes s b up n K)
def loss (s : State) (b up : Bool) (n K : Nat) := debt s b n (lanes s b up n K)

variable {s : State} {b up : Bool} {X : Int} {n a z K : Nat} {L : List Int}

theorem eligible (h : crossed s b up n K) :
    ∀ X∈lanes s b up n K, Cross s b X n ∧ Loans.depth s b X n≤K := by
  intro X hx
  obtain ⟨d,hd,hk,rfl⟩ := Tubes.mem_trail.mp hx
  have := Tubes.signed_back s b up n d
  unfold crossed at h
  rw [Tubes.depth_back]
  exact ⟨Loans.crossed (up:=up) (by omega) (by omega),hk⟩

theorem series (s : State) (b up : Bool) (n K : Nat) :
    basic s b n (lanes s b up n K)=4*K*(K+1) := by
  unfold lanes basic
  induction K with
  | zero => simp [Tubes.trail]
  | succ K ih =>
    rw [Tubes.trail,List.map_cons,List.sum_cons,Tubes.depth_back,ih]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one]
    omega

theorem short (h : crossed s b up n K) :
    4*K*(K+1)≤area (count s (focus s b up n K)) (n-2*K) (n+2*K+2) := by
  rw [←series s b up n K]
  exact plain (Tubes.distinct _ _ _) (eligible h)

theorem extended (h : crossed s b up n K) :
    4*K*(K+3)≤area (count s (focus s b up n K)) (n-(2*K+4)) (n+2*K+6)+
      8*loss s b up n K := by
  rw [←Tubes.series s b up n K]
  exact ledger (Tubes.distinct _ _ _) (eligible h)

theorem no_loss (h : ∀ X∈L, ∃ c, ∀ p, coord b p=X → s.board p=c) :
    debt s b n L=0 := by
  induction L with
  | nil => rfl
  | cons X L ih =>
    obtain ⟨c,hc⟩ := h X (List.mem_cons_self ..)
    have he : mixed s b X n=0 := flat (fun p hp q hq =>
      (hc p (member.mp hp).2).trans (hc q (member.mp hq).2).symm)
    have hl := ih (fun Y hy => h Y (List.mem_cons_of_mem X hy))
    change mixed s b X n+debt s b n L=0
    rw [he,hl]

theorem monochrome (h : crossed s b up n K)
    (hc : ∀ X∈lanes s b up n K, ∃ c, ∀ p, coord b p=X → s.board p=c) :
    4*K*(K+3)≤area (count s (focus s b up n K)) (n-(2*K+4)) (n+2*K+6) := by
  have ht := extended h
  rwa [loss,no_loss hc,Nat.mul_zero,Nat.add_zero] at ht

theorem hamming (h : crossed s b up n K) :
    4*K*(K+1)≤area (fun m => (support s m).length) (n-2*K) (n+2*K+2) :=
  Nat.le_trans (short h) (Tubes.compare (fun m => full s b n m _) _ _)

theorem deficit (f : FiniteState) (hd : L.Nodup) (n : Nat) (b : Bool) :
    debt f.toState b n L≤min f.black.length (f.run n).black.length := by
  have ht (c : Bool) : (select c (points f.toState b n L) f.toState).Nodup :=
    (unique_points _ _ _ _).filter _
  rw [Nat.le_min]
  constructor
  · apply Nat.le_trans (debt_le _ _ _ hd true)
    apply (ht true).length_le_of_subset
    intro p hp
    have he : f.toState.board p=true := of_decide_eq_true (List.mem_filter.mp hp).2
    exact of_decide_eq_true he
  · apply Nat.le_trans (debt_le _ _ _ hd false)
    apply (ht false).length_le_of_subset
    intro p hp
    obtain ⟨hm,hc⟩ := List.mem_filter.mp hp
    have he : f.toState.board p=false := of_decide_eq_true hc
    have hx := support_mem.mp (List.mem_filter.mp hm).1
    rw [he,←f.toState_run] at hx
    have he' : (f.run n).toState.board p=true := by
      cases hh : (f.run n).toState.board p <;> simp_all only [ne_eq,not_true_eq_false]
    exact of_decide_eq_true he'

theorem finite (f : FiniteState) (h : crossed f.toState b up n K) :
    4*K*(K+3)≤area (count f.toState (focus f.toState b up n K))
      (n-(2*K+4)) (n+2*K+6)+8*min f.black.length (f.run n).black.length := by
  have hd : loss f.toState b up n K≤min f.black.length (f.run n).black.length :=
    deficit f (Tubes.distinct _ _ _) n b
  have := extended h
  omega

end LangtonsAnt.BlackCountBound.Sluice.XorArea
