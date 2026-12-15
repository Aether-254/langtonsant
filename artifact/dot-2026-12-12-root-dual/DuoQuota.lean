import DuoReplay

/-!
# A finite quota for each slope above 5/24

The cutoff is the largest usable grade, with no premise on the
second site's position. All lower tests use just a horizontal neighbor
of the origin on an initially finite board.
-/

namespace LangtonsAnt.RangePower.Root.Duo
open Phase (inside)

def select (c L : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => if c*grade (j+1)≤L*244530 then j+1 else select c L j

def quota (c L : Nat) := select c L 30
def deadline (c L : Nat) := L*quota c L/c
def Samples := ∀ j≤30, Admits j (grade j)

variable {p q : Point} {s : State} {m n c L : Nat}

theorem select_ok (c L n : Nat) :
    select c L n≤n ∧ c*grade (select c L n)≤L*244530 := by
  induction n with
  | zero => simp [select,grade]
  | succ n ih =>
    rw [select]
    split
    · exact ⟨Nat.le_refl _,by assumption⟩
    · exact ⟨Nat.le_succ_of_le ih.1,ih.2⟩

theorem select_max {j : Nat} (hl : j≤n) (hg : c*grade j≤L*244530) :
    j≤select c L n := by
  induction n with
  | zero => exact hl
  | succ n ih =>
    rw [select]
    split
    · exact hl
    · apply ih
      rcases Nat.eq_or_lt_of_le hl with rfl|h
      · contradiction
      · omega

theorem horizon_upper (hc : seek m 0 0 0 Profile.white=true) (hd : 5*L<24*c)
    (h : Pace p q s c L n) : inside [p,q] s n≤quota c L ∧ n≤deadline c L := by
  obtain ⟨h₀,_,_,_,_,_,h₁⟩ := pace_bounds hc hd h
  have ht := select_max h₀ h₁
  refine ⟨ht,?_⟩
  apply (Nat.le_div_iff_mul_le (by omega : 0<c)).mpr
  rw [Nat.mul_comm]
  exact Nat.le_trans (h _ (Nat.le_refl _)) (Nat.mul_le_mul_left _ ht)

theorem horizon_lower (hw : Samples) (hd : 5*L<24*c) (hn : n≤deadline c L) :
    ∃ s q, Canonical s ∧ FiniteSupport s.board ∧ Side q ∧ Pace O q s c L n := by
  obtain ⟨hj,hg⟩ := select_ok c L 30
  obtain ⟨s,q,hc,hf,hs,he⟩ := hw _ hj
  have hu := (Nat.le_div_iff_mul_le (by omega : 0<c)).mp hn
  rw [Nat.mul_comm] at hu
  exact ⟨s,q,hc,hf,hs,he _ _ _ hg hu⟩

theorem horizon_of (hc : seek m 0 0 0 Profile.white=true) (hw : Samples)
    (hd : 5*L<24*c) : (∃ p q s, Pace p q s c L n) ↔ n≤deadline c L := by
  constructor
  · rintro ⟨_,_,_,h⟩
    exact (horizon_upper hc hd h).2
  · intro hn
    obtain ⟨t,z,_,_,_,h⟩ := horizon_lower hw hd hn
    exact ⟨O,z,t,h⟩

theorem peak_lower (hw : Samples) (hn : n≤143) :
    ∃ s q, Canonical s ∧ FiniteSupport s.board ∧ Side q ∧ Peak O q s n := by
  obtain ⟨s,z,hc,hf,hs,he⟩ := hw 30 (Nat.le_refl _)
  have ht := he 716 3432 n (by decide) (by omega)
  refine ⟨s,z,hc,hf,hs,?_⟩
  intro k hk hu
  have := ht k hu
  omega

theorem peak_of (hc : seek m 0 0 0 Profile.white=true) (hw : Samples) :
    (∃ p q s, Peak p q s n) ↔ n≤143 := by
  constructor
  · rintro ⟨_,_,_,h⟩
    exact (peak_bound hc h).2.1
  · intro hn
    obtain ⟨t,z,_,_,_,h⟩ := peak_lower hw hn
    exact ⟨O,z,t,h⟩

end LangtonsAnt.RangePower.Root.Duo
