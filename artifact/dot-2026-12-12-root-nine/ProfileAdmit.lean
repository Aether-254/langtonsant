import RootProfile
import RootPlayback

/-!
# Realizing grades by finite boards

A witness for one grade has a finite initial black set, enough visits at
a chosen horizon, and the required running pace until then. After that
horizon no further visits are needed to certify the lower bound.
-/

namespace LangtonsAnt.RangePower.Root.Profile

def Admits (j g : Nat) : Prop :=
  ∃ s, Canonical s ∧ FiniteSupport s.board ∧
    ∀ c L n, c*g ≤ L*630 → c*n ≤ L*j → Through s O c L n

variable {i j g m T V : Nat} {s : State}

theorem Admits.mono (h : Admits j g) (hi : i ≤ j) : Admits i g := by
  obtain ⟨s,hc,hf,ht⟩ := h
  exact ⟨s,hc,hf,fun c L n hd hn =>
    ht c L n hd (Nat.le_trans hn (Nat.mul_le_mul_left L hi))⟩

theorem one : Admits 1 0 := by
  refine ⟨sample [],sample_canonical _,sample_finite _,?_⟩
  intro c L n _ hn k hk
  by_cases he : k=0
  · simp [he]
  have hv := split (sample []) O 1 (k-1)
  rw [Nat.add_sub_of_le (by omega : 1 ≤ k)] at hv
  have hh : visits (sample []) 1 O=1 := by
    simp [sample,visits,DiagonalStrip.visitTimes,List.range_succ]
  exact Nat.le_trans (Nat.mul_le_mul_left c hk)
    (Nat.le_trans hn (Nat.mul_le_mul_left L (by omega)))

def replay (j g : Nat) : Nat → Nat → Nat → State → Bool
  | 0,T,V,_ => decide (630*T ≤ g*V ∧ j ≤ V)
  | m+1,T,V,s =>
    decide (630*T ≤ g*V) && replay j g m (T+1) (V+tick s.pos) (step s)

theorem replay_spec (h : replay j g m T V s=true) :
    Ledger 630 g T V m s ∧ j ≤ V+visits s m O := by
  induction m generalizing T V s with
  | zero =>
    rw [replay,decide_eq_true_eq] at h
    constructor
    · intro k hk
      simpa [Nat.eq_zero_of_le_zero hk,visits,DiagonalStrip.visitTimes] using h.1
    · exact Nat.le_trans h.2 (Nat.le_add_right _ _)
  | succ m ih =>
    rw [replay,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨he,hv⟩ := ih h.2
    exact ⟨Ledger.cons h.1 he,by rwa [split_one,←Nat.add_assoc]⟩

theorem admitted (cells : List Point) (m : Nat)
    (h : replay j g m 0 0 (sample cells)=true) : Admits j g := by
  obtain ⟨he,hv⟩ := replay_spec h
  refine ⟨sample cells,sample_canonical _,sample_finite _,?_⟩
  intro c L n hd hn k hk
  by_cases ht : k ≤ m
  · have hh := he k ht
    rw [Nat.zero_add,Nat.zero_add] at hh
    have hu := Nat.le_trans (Nat.mul_le_mul_left c hh)
      (show c*(g*visits (sample cells) k O) ≤ L*630*visits (sample cells) k O by
        rw [←Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ hd)
    rw [show c*(630*k)=630*(c*k) by ac_rfl,
        show L*630*visits (sample cells) k O=630*(L*visits (sample cells) k O) by ac_rfl] at hu
    exact Nat.le_of_mul_le_mul_left hu (by decide)
  · have hw := split (sample cells) O m (k-m)
    rw [Nat.add_sub_of_le (by omega : m ≤ k)] at hw
    exact Nat.le_trans (Nat.mul_le_mul_left c hk)
      (Nat.le_trans hn (Nat.mul_le_mul_left L (by omega)))

end LangtonsAnt.RangePower.Root.Profile
