import ReturnSparse

/-!
# Explicit anti-concentration from a single empty horizontal segment

The empty segment is d steps above p, extending to its right. Time
elsewhere, even on the far side of this segment, is unrestricted.
An application gives a site-uniform bound for every slab-confined
time window, with depth measured from the nearer boundary.
-/
namespace LangtonsAnt.Returns
open DiagonalStrip

def scale (d k : Nat) : Nat := (32*k)^(2^d)

def span : Nat → Nat → Nat
  | 0, _ => 0
  | d+1, k => 4*k + span d (32*(k*k))

theorem scale_step (d k : Nat) : scale (d+1) k = scale d (32*(k*k)) := by
  unfold scale
  rw [Nat.pow_succ 2 d,Nat.mul_comm (2^d),Nat.pow_mul,
    Nat.pow_two,Nat.mul_assoc 32 k,Nat.mul_left_comm k 32]

theorem scale_lower (d k : Nat) : 32*k ≤ scale d k := by
  by_cases hk : k = 0
  · simp [hk]
  have h := Nat.pow_le_pow_right (show 0 < 32*k by omega)
    (show 1 ≤ 2^d from Nat.pow_pos (by decide))
  rwa [Nat.pow_one] at h

def ClearCap (s : State) (p : Point) (n d k : Nat) : Prop :=
  ∀ i : Nat, i ≤ span d k → ∀ t < n, (run s t).pos ≠ (p.1+i,p.2+d)

variable {s : State} {p : Point} {n d k : Nat}

theorem ClearCap.restrict (h : ClearCap s p n (d+1) k) {i : Nat} (hi : i < 4*k) :
    ClearCap s (p.1+i,p.2+1) n d (32*(k*k)) := by
  intro j hj t ht
  have hw := h (i+j) (by rw [span];omega) t ht
  change _ ≠ (p.1+↑i+↑j,p.2+1+↑d)
  rw [show p.1+↑i+↑j=p.1+↑(i+j) by omega,show p.2+1+↑d=p.2+↑(d+1) by omega]
  exact hw

theorem ClearCap.budget (h : ClearCap s p n d k) :
    k*(visits s p n+4) ≤ n + scale d k := by
  induction d generalizing p k with
  | zero =>
    have he : visitTimes s p n = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i hi
      obtain ⟨ht,hp⟩ := mem_visitTimes.mp hi
      exact h 0 (Nat.zero_le _) _ ht (by simp [hp])
    have := scale_lower 0 k
    rw [visits,he,List.length_nil]
    omega
  | succ d ih =>
    have hn := averaged_current_sharp s p n k (scale (d+1) k) (by
      intro i hi
      rw [scale_step]
      exact ih (h.restrict hi))
    have hh := scale_lower (d+1) k
    rw [Nat.mul_add]
    omega

theorem ceiling_visits (k : Nat)
    (h : ∀ j < n, (run s j).pos.2 < p.2+d) :
    k*(visits s p n+4) ≤ n + scale d k := by
  apply ClearCap.budget
  intro i _ t ht he
  have := h t ht
  rw [he] at this
  exact (Int.lt_irrefl _) this

theorem strip_visits (k H : Nat) (Y : Int)
    (h : ∀ j < n, Y ≤ (run s j).pos.2 ∧ (run s j).pos.2 < Y+H) (p : Point) :
    k*(visits s p n+4) ≤ n + scale ((H+1)/2) k := by
  by_cases hu : Y+H ≤ p.2 + ↑((H+1)/2)
  · exact ceiling_visits k (fun j hj => Int.lt_of_lt_of_le (h j hj).2 hu)
  · rw [← visits_rotate s .south p n]
    apply ceiling_visits
    intro j hj
    have := h j hj
    rw [rotate_run]
    simp only [rotateState,rotatePoint]
    omega

/-- Uniform in the starting time and the site, not merely at a fixed
point with a site-dependent threshold. -/
theorem Strip.late_sparse (h : Strip s) (k : Nat) :
    ∃ U N : Nat, ∀ T ≥ U, ∀ n ≥ N, ∀ p, k*visits (run s T) p n ≤ n := by
  obtain ⟨H,U,hU⟩ := h
  let D := 2*H+1
  refine ⟨U,scale ((D+1)/2) (2*k),fun T hT n hn p => ?_⟩
  have hb := strip_visits (s := run s T) (n := n) (2*k) D (-(H:Int)) (by
    intro j _
    have := hU (T+j) (by omega)
    rw [← run_add]
    dsimp [D]
    omega) p
  rw [Nat.mul_assoc,Nat.mul_add k] at hb
  omega

theorem visits_add (s : State) (p : Point) (m n : Nat) :
    visits s p (m+n) = visits s p m + visits (run s m) p n := by
  induction n with
  | zero => simp [visits,visitTimes]
  | succ n ih =>
    rw [← Nat.add_assoc,visits_step,visits_step,ih,run_add,Nat.add_assoc]

theorem Strip.uniform_sparse (h : Strip s) (k : Nat) :
    ∃ L : Nat, ∀ T n : Nat, L ≤ n → ∀ p, k*visits (run s T) p n ≤ n := by
  obtain ⟨U,N,hN⟩ := h.late_sparse (2*k)
  refine ⟨U+N+2*(k*U),fun T n hn p => ?_⟩
  have hb := hN (T+U) (by omega) (n-U) (by omega) p
  rw [run_add,Nat.mul_assoc] at hb
  have he := visits_add (run s T) p U (n-U)
  rw [show U+(n-U)=n by omega] at he
  have hf := Nat.mul_le_mul_left k (visits_le (run s T) p U)
  rw [he,Nat.mul_add]
  omega

end LangtonsAnt.Returns
