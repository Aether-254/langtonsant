import SignLaceRow

/-!
# A start-index threshold over a cofinal family of rows

Each sufficiently late open span of mD steps contains an ordered row
of m witnesses with the requested age already at the left cut.
Minimize a threshold over all admissible rows after a chosen cutoff.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Interlace

open Bilateral Bilateral.Active Age

variable {s : State} {P D T A B H G M n r k i j c : Nat}
  {xs ys zs : List (Nat × Nat)} {x y : Nat × Nat}

theorem rows (h : FrequentOld s P D) (T A m : Nat) :
    ∃ B, ∀ n, B≤n → ∃ xs, Row s P T A n (m*D) xs ∧ xs.length=m := by
  obtain ⟨B,hb⟩ := ends_at h T (A+m*D)
  refine ⟨B,?_⟩
  intro n hn
  suffices ∀ r, r≤m → ∃ xs, Row s P T A n (r*D) xs ∧ xs.length=r from
    this m (Nat.le_refl _)
  intro r
  induction r with
  | zero => exact fun _ => ⟨[],⟨by simp,by simp⟩,rfl⟩
  | succ r ih =>
    intro hr
    obtain ⟨xs,hx,hl⟩ := ih (by omega)
    obtain ⟨i,j,hi,ha,hj,ht,hv,hw,hc,hs,hu⟩ := hb (n+r*D) (by omega)
    have hm := Nat.mul_le_mul_right D (show r≤m by omega)
    rw [Nat.succ_mul]
    refine ⟨xs++[(i,j)],⟨List.pairwise_append.mpr ⟨hx.order,by simp,?_⟩,?_⟩,by simp [hl]⟩
    · intro x hh y hy
      have := (hx.each x hh).before
      rw [List.mem_singleton.mp hy];dsimp;omega
    intro x hh
    rcases List.mem_append.mp hh with he|he
    · have hq := hx.each x he
      exact hq.wider hq.old (Nat.le_refl _) (by omega)
    rw [List.mem_singleton.mp he]
    exact ⟨hv,hi,by dsimp;omega,by dsimp;omega,by dsimp;omega,hw,hc,hs,hu⟩

def Below (s : State) (P T A M B k c : Nat) :=
  ∃ n xs, B≤n ∧ Row s P T A n M xs ∧ k≤xs.length ∧ ∀ x∈xs, x.1≤c

def Minimal (s : State) (P T A M B k c : Nat) :=
  Below s P T A M B k c ∧ ∀ r, r<c → ¬Below s P T A M B k r

theorem attain (hk : 0<k) (h : Minimal s P T A M B k c)
    (hn : B≤n) (hx : Row s P T A n M xs) (hl : k≤xs.length)
    (hb : ∀ x∈xs, x.1≤c) : ∃ x∈xs, x.1=c := by
  apply Classical.byContradiction
  intro he
  have hh : ∀ x∈xs, x.1<c := by
    intro x hu
    have hv := hb x hu
    have hm : x.1≠c := fun ht => he ⟨x,hu,ht⟩
    omega
  have hp : 0<c := by
    cases xs with
    | nil => simp at hl;omega
    | cons x xs => have := hh x List.mem_cons_self;omega
  exact h.2 (c-1) (by omega) ⟨n,xs,hn,hx,hl,fun x hu => by have := hh x hu;omega⟩

theorem threshold (hn : B≤n) (hx : Row s P T A n M xs) (hl : k≤xs.length) :
    ∃ c, Minimal s P T A M B k c := by
  apply exists_first_nat (Below s P T A M B k)
  exact ⟨n,n,xs,hn,hx,hl,fun x hu => by have := (hx.each x hu).old;omega⟩

end LangtonsAnt.SignTrace.Grid.Local.Limit.Interlace
