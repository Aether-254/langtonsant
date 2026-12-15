import DuoEnvelope

/-!
# Testing explicit finite witnesses

The replay follows the ant directly, not the upper-bound tape. All
grade witnesses use a horizontal neighbor of the origin as their
second site. The same replay certifies attained additive offsets.
-/

namespace LangtonsAnt.RangePower.Root.Duo
open Phase (inside)

def Side (q : Point) := q=(1,0) ∨ q=(-1,0)

def Admits (j g : Nat) : Prop :=
  ∃ s q, Canonical s ∧ FiniteSupport s.board ∧ Side q ∧
    ∀ c L n, c*g≤L*244530 → c*n≤L*j → Pace O q s c L n

def play (q : Point) (j g : Nat) : Nat → Nat → Nat → State → Bool
  | 0,T,V,_ => decide (244530*T≤g*V ∧ j=V)
  | m+1,T,V,s =>
    decide (244530*T≤g*V) && play q j g m (T+1) (V+touch q s.pos) (step s)

variable {s : State} {q : Point} {j g i m T V : Nat}

theorem Admits.mono (h : Admits j g) (hi : i≤j) : Admits i g := by
  obtain ⟨s,z,hc,hf,hs,ht⟩ := h
  exact ⟨s,z,hc,hf,hs,fun c L n hd hn =>
    ht c L n hd (Nat.le_trans hn (Nat.mul_le_mul_left L hi))⟩

theorem single : Admits 1 0 := by
  refine ⟨sample [],(1,0),sample_canonical _,sample_finite _,Or.inl rfl,?_⟩
  intro c L n _ hn k hk
  by_cases he : k=0
  · simp [he]
  have hv := Adaptive.split [O,(1,0)] (sample []) 1 (k-1)
  rw [Nat.add_sub_of_le (by omega : 1≤k)] at hv
  have hh : inside [O,(1,0)] (sample []) 1=1 := by
    rw [count_step,show inside [O,(1,0)] (step (sample [])) 0=0 by rfl]
    simp [sample,touch]
  exact Nat.le_trans (Nat.mul_le_mul_left c hk)
    (Nat.le_trans hn (Nat.mul_le_mul_left L (by omega)))

theorem play_spec (h : play q j g m T V s=true) :
    Ledger q 244530 g T V m s ∧ j=V+inside [O,q] s m := by
  induction m generalizing T V s with
  | zero =>
    rw [play,decide_eq_true_eq] at h
    refine ⟨?_,h.2⟩
    intro k hk
    rw [show k=0 by omega]
    exact h.1
  | succ m ih =>
    rw [play,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨he,hv⟩ := ih h.2
    refine ⟨?_,by rwa [count_step,←Nat.add_assoc]⟩
    intro k hk
    cases k with
    | zero => exact h.1
    | succ k =>
      rw [count_step,←Nat.add_assoc,show T+k+1=T+1+k by omega,←Nat.add_assoc]
      exact he k (by omega)

theorem realized (cells : List Point) (m : Nat) (hq : Side q)
    (h : play q j g m 0 0 (sample cells)=true) :
    Admits j g ∧ inside [O,q] (sample cells) m=j := by
  obtain ⟨he,hv⟩ := play_spec h
  rw [Nat.zero_add] at hv
  refine ⟨⟨sample cells,q,sample_canonical _,sample_finite _,hq,?_⟩,hv.symm⟩
  intro c L n hd hn k hk
  by_cases ht : k≤m
  · have hh := he k ht
    rw [Nat.zero_add,Nat.zero_add] at hh
    have hu := Nat.le_trans (Nat.mul_le_mul_left c hh)
      (show c*(g*inside [O,q] (sample cells) k) ≤ L*244530*inside [O,q] (sample cells) k by
        rw [←Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ hd)
    rw [show c*(244530*k)=244530*(c*k) by ac_rfl,
        show L*244530*inside [O,q] (sample cells) k=244530*(L*inside [O,q] (sample cells) k)
          by ac_rfl] at hu
    exact Nat.le_of_mul_le_mul_left hu (by decide)
  · have hw := Adaptive.split [O,q] (sample cells) m (k-m)
    rw [Nat.add_sub_of_le (by omega : m≤k)] at hw
    exact Nat.le_trans (Nat.mul_le_mul_left c hk)
      (Nat.le_trans hn (Nat.mul_le_mul_left L (by omega)))

end LangtonsAnt.RangePower.Root.Duo
