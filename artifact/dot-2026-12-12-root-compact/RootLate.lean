import RootCompact

/-!
# Fixed orbit and fixed site: an exact rational threshold dichotomy

The limiting state matches arbitrarily late actual snapshots on every
finite test list. Its positive-frequency bounds hold on *every* prefix
from time zero, not merely along a subsequence of lengths. This limit
need not itself be a state on the original orbit.
-/

namespace LangtonsAnt.RangePower.Root
open Occupation (count Vanishes)
noncomputable section

def Late (s t : State) : Prop :=
  ∀ (A : List Point) (U : Nat), ∃ T ≥ U, Match t (run s T) A

variable {s t : State} {p : Point} {c L : Nat}

theorem incompatible {D n v : Nat} (hn : 0 < n) (h : c*n ≤ L*v)
    (hg : D*(L*v) + n ≤ D*(c*n)) : False := by
  have := Nat.mul_le_mul_left D h
  omega

theorem gap_iff_test :
    Gap s p c L ↔ ∃ M U, 0 < M ∧ ∀ T ≥ U, ¬Through (run s T) p c L M := by
  constructor
  · rintro ⟨D,N,_,h⟩
    exact ⟨N+1,0,Nat.zero_lt_succ _,fun T _ ht =>
      incompatible (Nat.zero_lt_succ _) (ht _ (Nat.le_refl _)) (h T _ (Nat.le_succ _))⟩
  · rintro ⟨M,U,hm,hh⟩
    exact gap_of_test hm hh

theorem Late.transfer (h : Late s t) (ht : Forever t p c L) (M U : Nat) :
    ∃ T ≥ U, Through (run s T) p c L M := by
  obtain ⟨T,hu,hm⟩ := h (probes t M) U
  exact ⟨T,hu,hm.through (fun i _ => ht i)⟩

theorem Late.no_gap (h : Late s t) (ht : Forever t p c L) : ¬Gap s p c L := by
  intro hg
  obtain ⟨M,U,_,hf⟩ := gap_iff_test.mp hg
  obtain ⟨T,hu,hh⟩ := h.transfer ht M U
  exact hf _ hu hh

theorem no_gap_iff (hc : 0 < c) :
    ¬Gap s p c L ↔ ∃ t, t.pos=p ∧ Late s t ∧ Forever t p c L := by
  constructor
  · intro hg
    have he (i : Nat) : ∃ T ≥ i, Through (run s T) p c L (i+1) := by
      apply Classical.byContradiction
      intro hn
      exact hg (gap_of_test (M:=i+1) (U:=i) (Nat.zero_lt_succ _)
        (fun T ht hv => hn ⟨T,ht,hv⟩))
    let T i := Classical.choose (he i)
    obtain ⟨t,a,hp,ha,_,ht,hf⟩ := compact_prefixes hc (p:=p) (L:=L)
      (fun i => run s (T i)) (fun i => (Classical.choose_spec (he i)).2)
    refine ⟨t,hp,?_,hf⟩
    intro A U
    obtain ⟨N,hN⟩ := ht A
    exact ⟨T (a (N+U)),Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (ha _))
      (Classical.choose_spec (he _)).1,hN _ (Nat.le_add_right _ _)⟩
  · rintro ⟨t,_,ht,hf⟩
    exact ht.no_gap hf

theorem margin {n v : Nat} (h : (L+1)*v ≤ n) :
    (L+1)*(L*v) + n ≤ (L+1)*(1*n) := by
  have hu := Nat.mul_le_mul_left L h
  rw [Nat.one_mul,Nat.add_mul L 1 n,Nat.one_mul]
  rw [show (L+1)*(L*v) = L*((L+1)*v) by ac_rfl]
  omega

theorem dilute {D n v : Nat} (hd : 0 < D)
    (h : D*(L*v)+n ≤ D*(1*n)) : L*v ≤ n := by
  rw [Nat.one_mul] at h
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_right _ _) h) hd

theorem vanishes_iff_gaps :
    Vanishes (fun _ _ => True) s p ↔ ∀ L, Gap s p 1 L := by
  constructor
  · intro hv L
    obtain ⟨N,hN⟩ := hv (L+1)
    exact ⟨L+1,N,Nat.zero_lt_succ _,fun T n hn => margin (hN _ _ hn trivial)⟩
  · intro hg L
    obtain ⟨D,N,hd,hN⟩ := hg L
    exact ⟨N,fun T n hn _ => dilute hd (hN _ _ hn)⟩

theorem vanishes_iff :
    Vanishes (fun _ _ => True) s p ↔ ¬∃ t L, Late s t ∧ Forever t p 1 L := by
  rw [vanishes_iff_gaps]
  constructor
  · rintro h ⟨t,L,ht,hf⟩
    exact ht.no_gap hf (h L)
  · intro h L
    apply Classical.byContradiction
    intro hn
    obtain ⟨t,_,ht,hf⟩ := (no_gap_iff (Nat.zero_lt_succ _)).mp hn
    exact h ⟨t,L,ht,hf⟩

end
end LangtonsAnt.RangePower.Root
