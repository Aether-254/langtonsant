import RootCeiling
import RootSearch

/-!
# A simultaneous occupation-profile check

The score of a prefix with T queries and V visits is floor(630 T/V).
The cumulative maximum q gives a necessary inequality c q ≤ 630 L for
any test c T ≤ L V holding on every prefix. At V = 0 the division returns
zero. Only the initial empty prefix can have V = 0 on a surviving path.
-/

namespace LangtonsAnt.RangePower.Root.Profile

def grade (j : Nat) : Nat :=
  if j ≤ 1 then 0 else if j ≤ 4 then 2520 else if j ≤ 5 then 3150 else
  if j ≤ 7 then 4032 else if j ≤ 8 then 4320 else if j ≤ 9 then 4725 else
  if j ≤ 10 then 5040 else if j ≤ 12 then 5320 else if j ≤ 13 then 5460 else 5670

def white : Tape := ⟨0,0,.north,1,0⟩

def grow (T V q : Nat) := max q (630*T/V)

def close (T V : Nat) (t : Tape) :=
  decide (0 < t.delay) && decide (100*V ≤ 11*(T+t.delay))

def pass (T V q : Nat) :=
  decide (V ≤ 15) && decide (100*V ≤ 11*T+305) && decide (grade V ≤ q)

def scan : Nat → Nat → Nat → Nat → Tape → Bool
  | 0,T,V,_,t => close T V t
  | m+1,T,V,q,t =>
    close T V t ||
      let w := V+t.hit
      let u := grow T V q
      (pass (T+1) w u && t.check (fun col => scan m (T+1) w u (t.advance col)))

def Bounds (c L T V : Nat) : Prop :=
  V ≤ 15 ∧ 100*V ≤ 11*T+305 ∧ c*grade V ≤ L*630

variable {c L T V q m n : Nat} {s : State} {t : Tape}

theorem grow_le (h : c*T ≤ L*V) (hq : c*q ≤ L*630) :
    c*grow T V q ≤ L*630 := by
  unfold grow
  rcases Nat.le_total (630*T/V) q with he|he
  · rwa [Nat.max_eq_left he]
  rw [Nat.max_eq_right he]
  by_cases hv : V=0
  · simp [hv]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < V by omega)
  rw [Nat.mul_assoc c]
  exact Nat.le_trans (Nat.mul_le_mul_left c (Nat.div_mul_le_self _ _))
    (by rw [show c*(630*T)=630*(c*T) by ac_rfl,
            show L*630*V=630*(L*V) by ac_rfl]
        exact Nat.mul_le_mul_left _ h)

theorem positive (hd : 11*L < 100*c) (ht : 0 < T) (h : c*T ≤ L*V) :
    11*T < 100*V := by
  have hu := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hd ht)
    (show 100*c*T ≤ 100*(L*V) by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left 100 h)
  rw [show 11*L*T=L*(11*T) by ac_rfl,show 100*(L*V)=L*(100*V) by ac_rfl] at hu
  exact Nat.lt_of_mul_lt_mul_left hu

theorem close_free (hd : 11*L < 100*c) (hg : t.Good s) (hl : Ledger c L T V n s)
    (hc : close T V t=true) : visits s n O=0 := by
  simp only [close,hg.delay,Bool.and_eq_true,decide_eq_true_eq] at hc
  apply distance_free
  apply Nat.le_of_not_gt
  intro hn
  have he := hl _ (Nat.le_of_lt hn)
  rw [distance_free (Nat.le_refl _),Nat.add_zero] at he
  have hu := positive hd (by omega) he
  omega

theorem pass_bounds (hp : pass T V q=true) (hq : c*q ≤ L*630) :
    Bounds c L T V := by
  simp only [pass,Bool.and_eq_true,decide_eq_true_eq] at hp
  exact ⟨hp.1.1,hp.1.2,Nat.le_trans (Nat.mul_le_mul_left c hp.2) hq⟩

private theorem bounds_without_hits (hp : pass T V q=true) (hq : c*q ≤ L*630)
    (he : visits s n O=0) : Bounds c L (T+n) (V+visits s n O) := by
  rw [he,Nat.add_zero]
  obtain ⟨hv,hb,hh⟩ := pass_bounds hp hq
  exact ⟨hv,by omega,hh⟩

theorem scan_bounds (hc : scan m T V q t=true) (hp : pass T V q=true)
    (hg : t.Good s) (hd : 11*L < 100*c) (hq : c*q ≤ L*630) (hl : Ledger c L T V n s) :
    Bounds c L (T+n) (V+visits s n O) := by
  induction m generalizing T V q t s n with
  | zero =>
    rw [scan] at hc
    exact bounds_without_hits hp hq (close_free hd hg hl hc)
  | succ m ih =>
    rw [scan,Bool.or_eq_true] at hc
    rcases hc with he|hc
    · exact bounds_without_hits hp hq (close_free hd hg hl he)
    cases n with
    | zero => exact bounds_without_hits hp hq (by simp [visits,DiagonalStrip.visitTimes])
    | succ n =>
      simp only [Bool.and_eq_true,hg.hit] at hc
      have ht : c*T ≤ L*V := by
        simpa [visits,DiagonalStrip.visitTimes] using hl 0 (Nat.zero_le _)
      have hh := ih (hg.check hc.2) hc.1 hg.advance (grow_le ht hq) hl.next
      rw [split_one,←Nat.add_assoc V,show T+(n+1)=T+1+n by omega]
      exact hh

end LangtonsAnt.RangePower.Root.Profile
