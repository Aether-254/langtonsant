import SignYieldLaw

/-!
# Charging a missed source flag in each disjoint block

FrequentOld uses an open interval (n,n+D+1), so the packing width
is D. The first B+1 indices are discarded just once. Misses are
first-visit failures relative to the chosen fixed start a.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Profiles

open Bilateral Bilateral.Active Limit Limit.Age

variable {s z : State} {T W P i j k a b d n m r t u A B C D : Nat}
  {f g : Nat → Prop} {p : Point} {v : Point}

def Thick (f : Nat → Prop) (B D : Nat) :=
  ∀ t, B≤t → ∃ j, t≤j ∧ j<t+D ∧ f j

theorem event (h : a≤j) (hn : j<a+n) (he : f j) : 1≤tally f a n := by
  have hx := mono (by omega : j-a+1≤n) f a
  rw [tally,show a+(j-a)=j by omega,tick_on he] at hx
  omega

theorem Thick.many (h : Thick f B D) (ha : B≤a) (m : Nat) :
    m≤tally f a (D*m) := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    obtain ⟨j,hj,hn,he⟩ := h (a+D*m) (by omega)
    have := event hj hn he
    rw [Nat.mul_succ,split]
    omega

theorem Thick.charge (h : Thick f (a+C) D) (n : Nat) :
    (n-C)/D ≤ tally f a n := by
  by_cases hn : n<C
  · rw [show n-C=0 by omega,Nat.zero_div]
    exact Nat.zero_le _
  have hx := h.many (Nat.le_refl _) ((n-C)/D)
  have hv := Nat.mod_add_div (n-C) D
  have ht := mono (by omega : C+D*((n-C)/D)≤n) f a
  rw [split] at ht
  omega

theorem Thick.priced (h : Thick f (a+C) D) (hd : 0<D) (n : Nat) :
    n < D*tally f a n+C+D := by
  have hx := Nat.mul_le_mul_left D (h.charge n)
  have hv := Nat.mod_add_div (n-C) D
  have := Nat.mod_lt (n-C) hd
  omega

theorem paid (h : FrequentOld s P (D+1)) (a : Nat) :
    ∃ C, Thick (Miss s P a) (a+C) D := by
  obtain ⟨B,hb⟩ := h a 0
  refine ⟨B+1,?_⟩
  intro t ht
  obtain ⟨i,j,hj⟩ := hb (t-1) (by omega)
  have := hj.after
  have := hj.soon
  exact ⟨j,by omega,by omega,hj.initial,
    fun he => he i hj.start hj.order hj.same⟩

def Loss (s : State) (P D a C : Nat) :=
  ∀ n, D*size s a n + n ≤ D*quota s P a n + C

theorem cost (h : FrequentOld s P (D+1)) (hc : Base s P T W) (hd : 0<D) (a : Nat) :
    ∃ C, (∀ n, size s a n + (n-C)/D ≤ quota s P a n + (T+W)) ∧
      Loss s P D a (D*(T+W)+C+D-1) := by
  obtain ⟨C,hh⟩ := paid h a
  refine ⟨C,?_,?_⟩
  · intro n
    have := hh.charge n
    have := hc.cap a n
    omega
  intro n
  have hx := Nat.mul_le_mul_left D (hc.cap a n)
  rw [Nat.mul_add,Nat.mul_add] at hx
  have := hh.priced hd n
  omega

theorem old (h : FrequentOld s P D) : 1<D := by
  obtain ⟨B,hb⟩ := h 0 0
  obtain ⟨_,_,hh⟩ := hb B (Nat.le_refl _)
  have := hh.soon
  have := hh.after
  omega

theorem lost (hs : Supply s) (h : Stable s P) (hp : 0<P) (hu : Unlimited s) :
    ∃ D, 0<D ∧ ∀ a, ∃ C, Loss s P D a C := by
  obtain ⟨D,_,hd⟩ := Age.fixed hs h hp hu
  obtain ⟨T,W,hb⟩ := base s hp
  have := old hd
  cases D with
  | zero => omega
  | succ D =>
    refine ⟨D,by omega,?_⟩
    intro a
    obtain ⟨_,_,he⟩ := cost hd hb (by omega) a
    exact ⟨_,he⟩

end LangtonsAnt.SignTrace.Grid.Local.Quota.Profiles
