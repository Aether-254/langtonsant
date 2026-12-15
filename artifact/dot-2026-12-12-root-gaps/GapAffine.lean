import GapSwing

/-!
# Uniform strict gaps versus bounded additive discrepancy

For fixed-orbit windows the threshold must hold with one offset
at every start (or eventually at every start). For the global
version even the finite, canonically rooted trajectories suffice.
-/

namespace LangtonsAnt.RangePower.Root.Shift

variable {s : State} {p : Point} {c L K N D n : Nat}

theorem relaxed (hd : 0<D) (h : ∀ n≥N, D*(L*visits s n p)+n ≤ D*(c*n)) (n : Nat) :
    L*visits s n p ≤ c*n+L*N := by
  by_cases hn : N≤n
  · have ht := h n hn
    exact Nat.le_trans (Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_right _ _) ht) hd)
      (Nat.le_add_right _ _)
  · have ht := Nat.mul_le_mul_left L (Nat.le_trans (Patch.visits_le_length s n p)
      (Nat.le_of_not_ge hn))
    omega

def exponent (c K : Nat) := (K/c+1)/2

def threshold (c L K : Nat) := horizon c L (exponent c K)

theorem exponent_iff {w : Nat} (hc : 0<c) : exponent c K ≤ w ↔ K < c*(2*w+1) := by
  rw [Nat.mul_comm c,← Nat.div_lt_iff_lt_mul hc]
  unfold exponent
  omega

theorem Swing.excess (hc : 0<c) (h : Swing s p c L (exponent c K)) :
    ∃ i, 0<i ∧ i<threshold c L K ∧ c*i+K < L*visits s i p := by
  obtain ⟨i,hi,ht,hv,_⟩ := h
  have := (exponent_iff (K:=K) hc).mp (Nat.le_refl _)
  exact ⟨i,hi,by unfold threshold;omega,by omega⟩

theorem orbit_short (hc : 0<c) : Gap s p c L ↔
    ∃ K U, ∀ T≥U, ∀ n<threshold c L K, L*visits (run s T) n p ≤ c*n+K := by
  constructor
  · rintro ⟨D,N,hd,hg⟩
    exact ⟨L*N,0,fun T _ n _ => relaxed hd (s:=run s T) (p:=p) (hg T) n⟩
  · rintro ⟨K,U,h⟩
    apply Classical.byContradiction
    intro hn
    obtain ⟨T,hT,_,hs⟩ := late hc hn (exponent c K) U
    obtain ⟨i,_,hi,he⟩ := hs.excess hc
    exact Nat.not_lt_of_ge (h T hT i hi) he

theorem orbit_affine (hc : 0<c) : Gap s p c L ↔
    ∃ K, ∀ T n, L*Occupation.count s T n p ≤ c*n+K := by
  constructor
  · rintro ⟨D,N,hd,hg⟩
    exact ⟨L*N,fun T => relaxed hd (s:=run s T) (p:=p) (hg T)⟩
  · rintro ⟨K,h⟩
    exact (orbit_short hc).mpr ⟨K,0,fun T _ n _ => h T n⟩

theorem global_short (hc : 0<c) : UniformGap c L ↔
    ∃ K, ∀ s, Canonical s → FiniteSupport s.board →
      ∀ n<threshold c L K, L*visits s n O ≤ c*n+K := by
  constructor
  · rintro ⟨D,N,hd,hg⟩
    exact ⟨L*N,fun s _ _ n _ => relaxed hd (hg s O) n⟩
  · rintro ⟨K,h⟩
    apply Classical.byContradiction
    intro hn
    obtain ⟨s,ha,hf,_,hs⟩ := canonical hc hn (exponent c K)
    obtain ⟨i,_,hi,he⟩ := hs.excess hc
    exact Nat.not_lt_of_ge (h s ha hf i hi) he

theorem global_affine (hc : 0<c) : UniformGap c L ↔
    ∃ K, ∀ s p n, L*visits s n p ≤ c*n+K := by
  constructor
  · rintro ⟨D,N,hd,hg⟩
    exact ⟨L*N,fun s p => relaxed hd (hg s p)⟩
  · rintro ⟨K,h⟩
    exact (global_short hc).mpr ⟨K,fun s _ _ n _ => h s O n⟩

end LangtonsAnt.RangePower.Root.Shift
