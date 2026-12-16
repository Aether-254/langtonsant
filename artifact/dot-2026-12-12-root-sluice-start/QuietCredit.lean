import QuietStartExact

/-!
# The largest startup credit at any sufficient denominator

After the first event, use the global worst-case block length
Q(W)+1. For the very first block use the exact peak at time a.
The credit accounts for the shorter initial delay and is optimal
for each fixed denominator at least Q(W)+1.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Start
open Lexicon (mark)
open Exact (Q price)

def Prices (W a d c : Nat) :=
  ∀ s : State, ∀ n, (((n+c)/d : Nat) : Int) ≤
    missCount s W a n+evictionCount s W a n

def credit (W a : Nat) := Q W-peak W a

variable {s : State} {W a n i d c : Nat}

theorem blocks (s : State) (hW : 0<W) (a i : Nat) :
    i≤mark s W a (i*price W) := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have ht : 0<mark s W (a+i*price W) (price W) := by
      apply Classical.byContradiction
      intro hn
      have he := bounded hW (by omega : mark s W (a+i*price W) (price W)=0)
      exact (Nat.not_succ_le_self _) he
    rw [Nat.succ_mul,Lexicon.split]
    omega

theorem quotient (s : State) (hW : 0<W) (a n : Nat) :
    n/price W ≤ mark s W a n :=
  Nat.le_trans (blocks s hW a _) (Lexicon.mono s W a (Nat.div_mul_le_self _ _))

theorem event_bound (s : State) (hW : 0<W) (a n : Nat) :
    ((n/price W : Nat) : Int) ≤ missCount s W a n+evictionCount s W a n := by
  rw [←Lexicon.events]
  exact Int.ofNat_le.mpr (quotient s hW a n)

theorem invoice (s : State) (hW : 0<W) (a n : Nat) :
    n≤peak W a+mark s W a n*price W := by
  by_cases h : n≤peak W a
  · omega
  let p := peak W a+1
  have hp : p≤n := by unfold p;omega
  have he : 0<mark s W a p := by
    apply Classical.byContradiction
    intro hn
    have hu := upper hW (by omega : mark s W a p=0)
    unfold p at hu
    omega
  have ht := Lexicon.split s W a p (n-p)
  rw [Nat.add_sub_of_le hp] at ht
  have hh : mark s W (a+p) (n-p)+1≤mark s W a n := by omega
  have hm := quotient s hW (a+p) (n-p)
  have hr := (Nat.div_lt_iff_lt_mul (Nat.succ_pos (Q W))).mp (Nat.lt_of_le_of_lt hm
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hh))
  change n-p<mark s W a n*price W at hr
  unfold p at hr
  omega

theorem sufficient (hW : 0<W) (hd : price W≤d) (hc : c+peak W a<d) :
    Prices W a d c := by
  intro s n
  have hu := invoice s hW a n
  have hh := Nat.mul_le_mul_left (mark s W a n) hd
  rw [←Lexicon.events]
  apply Int.ofNat_le.mpr
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by omega : 0<d)).mpr
  rw [Nat.succ_mul (mark s W a n)]
  omega

theorem necessary (hW : 0<W) (hd : 0<d) (h : Prices W a d c) : c+peak W a<d := by
  obtain ⟨f,_,_,_,_,hz⟩ := witness hW a
  have ht := h f.toState (peak W a)
  rw [←Lexicon.events,hz] at ht
  have hh := (Nat.div_lt_iff_lt_mul hd).mp (by omega : (peak W a+c)/d<1)
  rw [Nat.one_mul] at hh
  omega

theorem optimal (hW : 0<W) (hd : price W≤d) :
    Prices W a d c ↔ c+peak W a<d :=
  ⟨necessary hW (Nat.lt_of_lt_of_le (Nat.succ_pos _) hd),sufficient hW hd⟩

theorem exact_credit (hW : 0<W) : Prices W a (price W) c ↔ c≤credit W a := by
  have hh := uniform hW a
  rw [optimal hW (Nat.le_refl _),price,credit]
  omega

theorem credited (s : State) (hW : 0<W) (a n : Nat) :
    (((n+credit W a)/price W : Nat) : Int) ≤ missCount s W a n+evictionCount s W a n :=
  (exact_credit hW).mpr (Nat.le_refl _) s n

end LangtonsAnt.BlackCountBound.Sluice.Start
