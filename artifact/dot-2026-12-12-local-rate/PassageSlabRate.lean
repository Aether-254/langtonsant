import PassageLedger

/-!
# Quantitative local lower bound in every fresh slab

A crossed slab of W consecutive columns initially white beyond its near
edge requires at least W log₂log₂(W) / 11 observations *inside that slab*,
unless an entire translating cycle has already been witnessed. The local
rate is independent of both the time horizon and the slab location.
-/
namespace LangtonsAnt.FinitePassage

theorem paid_scale {k W : Nat} (hk : 2*k ≤ W.log2.log2) : k*slack k ≤ W := by
  by_cases hz : k = 0
  · simp [hz]
  have hw : W ≠ 0 := by intro h;rw [h,Nat.log2_zero,Nat.log2_zero] at hk;omega
  have hw' : W.log2 ≠ 0 := by intro h;rw [h,Nat.log2_zero] at hk;omega
  have hpow : k ≤ 2^(2^(2*k-1)) := by
    have hp : k < 2^k := Nat.lt_two_pow_self
    have hq : 2*k-1 < 2^(2*k-1) := Nat.lt_two_pow_self
    exact Nat.le_trans (Nat.le_of_lt hp) (Nat.pow_le_pow_right (by decide) (by omega))
  apply Nat.le_trans (Nat.mul_le_mul hpow (slack_bound (by omega)))
  rw [← Nat.pow_add, ← Nat.mul_two, ← Nat.pow_succ, show Nat.succ (2*k-1) = 2*k by omega]
  exact (Nat.le_log2 hw).mp ((Nat.le_log2 hw').mp hk)

/-- Every column strictly between the endpoints, with the near edge
included and the far edge excluded, was occupied for at least one step. -/
theorem crossing_mass {s : State} {A : Int} {W N : Nat} (h₀ : s.pos.1 ≤ A)
    (he : A+W ≤ (run s N).pos.1) : W ≤ band s A (A+W) N := by
  have hq (q : Int) (ha : A ≤ q) (hb : q < A+W) : 1 ≤ hits s q N := by
    obtain ⟨t,ht,hp,_⟩ := last_hit (Int.le_trans h₀ ha) (Int.lt_of_lt_of_le hb he)
    have h1 : hits s q (t+1) ≤ hits s q N := mass_mono s _ (by omega)
    have h2 : hits s q (t+1) = hits s q t + 1 := by simp [hits,mass,hp]
    omega
  simpa using band_floor (B := A+W) W A (Int.le_refl _) hq

/-- A finite local form of the catalogue estimate with the number of
near-edge returns absorbed using the cheapest column in the first half. -/
theorem slab_charge {s : State} {A : Int} {W N : Nat}
    (h₀ : s.pos.1 ≤ A) (hw : ∀ p : Point, A < p.1 → s.board p = false)
    (he : A+W ≤ (run s N).pos.1) (h : ¬ Witnessed s N) (k : Nat) :
    k*W ≤ 4*band s A (A+W) N + k*slack k := by
  let L := (W+1)/2
  have hW : W ≤ 2*L := by dsimp [L];omega
  have hL : 2*L ≤ W+1 := by dsimp [L];omega
  by_cases hx : ∃ q, A ≤ q ∧ q < A+L ∧ 2*hits s q N < k
  · obtain ⟨q,hq,hq',hh⟩ := hx
    have h1 := band_charge h₀ hw hq he h k
    have h2 := Nat.mul_le_mul_left k (show W ≤ 2*(A+W-q).toNat by omega)
    have h3 := Nat.mul_le_mul_right (slack k) (Nat.le_of_lt hh)
    rw [Nat.mul_left_comm] at h2
    rw [Nat.mul_assoc,Nat.mul_comm (hits s q N)] at h3
    omega
  · have h1 := band_floor (s := s) (N := N) (D := (k+1)/2) (B := A+W) L A (by omega) (by
      intro q hq hq'
      have h' : k ≤ 2*hits s q N := Nat.le_of_not_lt (fun hh => hx ⟨q,hq,hq',hh⟩)
      omega)
    have h2 := Nat.mul_le_mul (show k ≤ 2*((k+1)/2) by omega) hW
    rw [Nat.mul_assoc,Nat.mul_left_comm ((k+1)/2) 2] at h2
    omega

/-- Exact integer local escape-rate alternative, valid also for W = 0. -/
theorem slab_rate {s : State} {A : Int} {W N : Nat}
    (h₀ : s.pos.1 ≤ A) (hw : ∀ p : Point, A < p.1 → s.board p = false)
    (he : A+W ≤ (run s N).pos.1) (h : ¬ Witnessed s N) :
    W.log2.log2 * W ≤ 11*band s A (A+W) N := by
  let k := W.log2.log2/2
  have h1 := slab_charge h₀ hw he h k
  have h2 := paid_scale (k := k) (W := W) (by dsimp [k];omega)
  have h3 := crossing_mass h₀ he
  have h4 := Nat.mul_le_mul_right W (show W.log2.log2 ≤ 2*k+1 by dsimp [k];omega)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at h4
  omega

/-- A single low-work traversal suffices. No assumption is made on the
board to the west, the elapsed time, or the height of any column. -/
theorem slab_rate_trigger {s : State} {A : Int} {W N : Nat}
    (h₀ : s.pos.1 ≤ A) (hw : ∀ p : Point, A < p.1 → s.board p = false)
    (he : A+W ≤ (run s N).pos.1)
    (hfast : 11*band s A (A+W) N < W.log2.log2 * W) : Witnessed s N := by
  exact Classical.byContradiction (fun hn => Nat.not_le.mpr hfast (slab_rate h₀ hw he hn))

theorem nonperiodic_slab_rate {s : State} {A : Int} {W N : Nat}
    (h₀ : s.pos.1 ≤ A) (hw : ∀ p : Point, A < p.1 → s.board p = false)
    (he : A+W ≤ (run s N).pos.1) (h : ¬ PeriodicTail s) :
    W.log2.log2 * W ≤ 11*band s A (A+W) N :=
  slab_rate h₀ hw he (fun hwit => h hwit.periodic)

end LangtonsAnt.FinitePassage
