import ReturnTraffic

/-!
# Finite boundary pressure

In a finite ceiling window, K horizontal crossings of one exposed edge
force at least K, K−1, ..., 1 crossings on successive edges to its right.
The first and last buffer positions are only used to check the exposure.
-/
namespace LangtonsAnt.Returns

private def bursts (u : State) (x y : Int) : Nat → Nat
  | 0 => 0
  | d+1 => bursts u x y d + pulse u (x+d) y

private theorem bursts_zero (u : State) (x y : Int) (d : Nat)
    (h : ∀ i : Nat, i < d → ¬ Traverses u (x+i) y) : bursts u x y d = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [bursts,ih (fun i hi => h i (by omega)),pulse,ite_eq_right (h d (by omega))]

private theorem bursts_one (u : State) (x y : Int) (d : Nat) :
    bursts u x y d ≤ if (step u).dir.horizontal then 1 else 0 := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    rw [bursts,pulse]
    by_cases h : Traverses u (x+d) y
    · have h0 : bursts u x y d = 0 := by
        apply bursts_zero
        intro i hi hi'
        simp only [Traverses,Prod.ext_iff] at h hi'
        omega
      rw [h0,ite_eq_left h,ite_eq_left h.horizontal];omega
    · rw [ite_eq_right h,Nat.add_zero];exact ih

def sectionCount (s : State) (x y : Int) (d T : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sectionCount s x y d T n + bursts (run s (T+n)) x y d

theorem section_split (s : State) (x y : Int) (d T n : Nat) :
    sectionCount s x y (d+1) T n = sectionCount s x y d T n + traffic s (x+d) y T n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sectionCount,traffic,bursts,ih]
    omega

/-- Each step contributes at most once, and only on the horizontal phase. -/
theorem section_budget (s : State) (x y : Int) (d T n : Nat) :
    2*sectionCount s x y d T n ≤ n+1 := by
  suffices aux : 2*sectionCount s x y d T n +
      (if (step (run s (T+n))).dir.horizontal then 1 else 0) ≤ n+1 by omega
  induction n with
  | zero => rw [sectionCount];split <;> omega
  | succ n ih =>
    have h := bursts_one (run s (T+n)) x y d
    rw [sectionCount,← Nat.add_assoc]
    change 2*(_ + _) + (if (step (step (run s (T+n)))).dir.horizontal then 1 else 0) ≤ _
    rw [axis_turn]
    cases he : (step (run s (T+n))).dir.horizontal <;> simp [he] at h ih ⊢ <;> omega

def Exposed (s : State) (x y : Int) (d T n : Nat) : Prop :=
  ∀ i : Nat, i < d → ∀ t, T ≤ t → t < T+n →
    Traverses (run s t) (x+i) y → LeftSwap (run s t) (x+i) y

variable {s : State} {x y : Int} {d T n : Nat}

theorem Exposed.shorten (h : Exposed s x y (d+1) T n) : Exposed s x y d T n :=
  fun i hi => h i (by omega)

theorem Exposed.link (h : Exposed s x y (d+1) T n) :
    traffic s x y T n ≤ traffic s (x+d) y T n + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih h.shorten
    have h2 := window_balance (h (d+1) (by omega)) (by
      rw [show x+↑(d+1)-1=x+d by omega]
      exact h d (by omega))
    rw [show x+↑(d+1)-1=x+d by omega] at h2
    have hp := particle_bit (run s T) (x+↑(d+1),y)
    have hq := particle_bit (run s (T+n)) (x+↑(d+1),y)
    omega

theorem Exposed.triangle (h : Exposed s x y d T n) :
    2*(d*traffic s x y T n)+d ≤ 2*sectionCount s x y d T n + d*d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih h.shorten
    have h2 := h.link
    rw [section_split,Nat.succ_mul d _,Nat.succ_mul d _,Nat.mul_succ d _]
    omega

/-- K edge crossings force a matching triangular amount of horizontal
work, even if the rest of the trajectory is unrestricted. -/
theorem Exposed.pressure (h : Exposed s x y d T n) :
    2*(d*traffic s x y T n)+d ≤ n+1+d*d :=
  Nat.le_trans h.triangle (Nat.add_le_add_right (section_budget s x y d T n) _)

theorem ceiling_exposed (s : State) (x y : Int) (d T n : Nat)
    (h : ∀ j, T ≤ j → j ≤ T+n+2 → (run s j).pos.2 ≤ y) :
    Exposed s x y d (T+1) n := by
  intro i _ t ht ht' hc
  obtain ⟨m,rfl⟩ : ∃ m, t=m+1 := ⟨t-1,by omega⟩
  have ha := h m (by omega) (by omega)
  have hb := h (m+3) (by omega) (by omega)
  have avoid (a : Int) : (run s m).pos ≠ (a,y+1) :=
    fun he => by rw [he] at ha;simp only at ha;omega
  have avoid' (a : Int) : (run s (m+3)).pos ≠ (a,y+1) :=
    fun he => by rw [he] at hb;simp only at hb;omega
  exact exposed_swap (s := run s m) hc (avoid _) (avoid _) (avoid' _) (avoid' _)

/-- Exact square-root bound for horizontal edge use on a top boundary.
For K = traffic s x y (T+1) n it gives K²+K ≤ n+1. -/
theorem ceiling_pressure (s : State) (x y : Int) (T n : Nat)
    (h : ∀ j, T ≤ j → j ≤ T+n+2 → (run s j).pos.2 ≤ y) :
    let K := traffic s x y (T+1) n
    K*K+K ≤ n+1 := by
  let K := traffic s x y (T+1) n
  have := (ceiling_exposed s x y K T n h).pressure
  change 2*(K*K)+K ≤ n+1+K*K at this
  change K*K+K ≤ n+1
  omega

end LangtonsAnt.Returns
