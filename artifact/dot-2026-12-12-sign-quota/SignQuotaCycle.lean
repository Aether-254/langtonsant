import SignQuotaSites

/-!
# The source quota has exact block counts

The graph defining the quota is on the P phases, even for an orbit
whose moving metrics are not stable. The phase error between arbitrary
windows of the same length costs at most P−1 when P is positive.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota

open Bilateral Bilateral.Active

variable {s z : State} {T W P i j k a b d n m r t u A B C D : Nat}
  {f g : Nat → Prop} {p : Point} {v : Point}

theorem aligned (h : a%P=b%P) (s : State) (n : Nat) :
    quota s P a n = quota s P b n := by
  unfold quota
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally,tally,ih]
    have hc : Mark s P (a+n) = Mark s P (b+n) := by
      unfold Mark
      rw [Nat.add_mod_eq_add_mod_right n h]
    rw [hc]

theorem rotate (s : State) (P a : Nat) : quota s P a P = rate s P := by
  unfold rate quota
  induction a with
  | zero => rfl
  | succ a ih =>
    have he := split (Mark s P) a 1 P
    rw [Nat.add_comm 1 P,tally] at he
    have hx : Mark s P (a+P) = Mark s P a := by
      unfold Mark
      rw [Nat.add_mod_right]
    rw [hx] at he
    simp only [Nat.add_zero,tally,Nat.zero_add] at he
    omega

theorem advance (s : State) (P a n : Nat) :
    quota s P a (n+P) = quota s P a n + rate s P := by
  rw [←rotate s P (a+n)]
  exact split _ _ _ _

theorem blocks (s : State) (P a m : Nat) : quota s P a (m*P) = m*rate s P := by
  induction m with
  | zero => rw [Nat.zero_mul,Nat.zero_mul];rfl
  | succ m ih => rw [Nat.succ_mul,advance,ih,Nat.succ_mul]

theorem shift (s : State) (P a b n : Nat) :
    quota s P (a+b) n ≤ quota s P a n + b := by
  have hx := split (Mark s P) a b n
  rw [Nat.add_comm b n,split] at hx
  have := cap (Mark s P) (a+n) b
  unfold quota
  omega

theorem offset (hp : 0<P) (s : State) (a b n : Nat) :
    quota s P b n ≤ quota s P a n + (P-1) := by
  have ha := Nat.mod_lt a hp
  have hb := Nat.mod_lt b hp
  let d := (P+b%P-a%P)%P
  have hm : (a+d)%P=b%P := by
    unfold d
    rw [Nat.add_mod_mod,←Nat.mod_add_mod,show a%P+(P+b%P-a%P)=P+b%P by omega,
      Nat.add_mod_left,Nat.mod_mod]
  rw [←aligned hm]
  have ht : d<P := Nat.mod_lt _ hp
  exact Nat.le_trans (shift s P a d n) (Nat.add_le_add_left (by omega) _)

end LangtonsAnt.SignTrace.Grid.Local.Quota
