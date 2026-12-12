import PassageBursts

/-!
# A local obstruction to nonperiodic motion

Waiting at other locations is immaterial. On a nonperiodic finite-support
orbit, every increasingly wide block of newly reached columns requires
superlinear work *inside those columns*, uniformly in its location. The
observation horizon can be the first arrival at the far edge. In particular,
a bounded average local time in any arbitrarily long crossed blocks suffices
to force a periodic tail.
-/
namespace LangtonsAnt.FinitePassage
open DiagonalStrip EastExcursionReplay

/-- Count observations before N satisfying a test on the x coordinate. -/
def mass (s : State) (f : Int → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => mass s f n + if f (run s n).pos.1 then 1 else 0

theorem mass_mono (s : State) (f : Int → Bool) {m n : Nat} (h : m ≤ n) :
    mass s f m ≤ mass s f n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [mass]; omega

theorem mass_compare {s : State} {f g : Int → Bool} {n : Nat}
    (h : ∀ j, j < n → f (run s j).pos.1 = true → g (run s j).pos.1 = true) :
    mass s f n ≤ mass s g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have hb := ih (fun j hj => h j (by omega))
    simp only [mass]
    by_cases ht : f (run s n).pos.1 = true
    · rw [ite_eq_left ht, ite_eq_left (h n (by omega) ht)]; omega
    · rw [ite_eq_right ht]; omega

theorem mass_full {s : State} {f : Int → Bool} {m n : Nat}
    (hm : m ≤ n) (h : ∀ j, m ≤ j → j < n → f (run s j).pos.1 = true) :
    mass s f m + (n-m) ≤ mass s f n := by
  induction hm with
  | refl => simp
  | @step n hm ih =>
    have hb := ih (fun j hj hj' => h j hj (by omega))
    rw [mass,ite_eq_left (h n hm (by omega))]
    omega

def eastMass (s : State) (q : Int) (N : Nat) : Nat :=
  mass s (fun x => decide (q ≤ x)) N

def hits (s : State) (q : Int) (N : Nat) : Nat :=
  mass s (fun x => decide (q = x)) N

def band (s : State) (A B : Int) (N : Nat) : Nat :=
  mass s (fun x => decide (A ≤ x ∧ x < B)) N

private theorem last_below (s : State) (q : Int) (h₀ : s.pos.1 ≤ q) (N : Nat) :
    ∃ t ≤ N, (run s t).pos.1 ≤ q ∧
      ∀ j, t < j → j ≤ N → q < (run s j).pos.1 := by
  induction N with
  | zero => exact ⟨0,by omega,h₀,fun j hj hj' => by omega⟩
  | succ n ih =>
    by_cases h : (run s (n+1)).pos.1 ≤ q
    · exact ⟨n+1,by omega,h,fun j hj hj' => by omega⟩
    obtain ⟨t,ht,hb,ha⟩ := ih
    refine ⟨t,by omega,hb,fun j hj hj' => ?_⟩
    by_cases he : j = n+1
    · rw [he]; omega
    · exact ha j hj (by omega)

/-- Last visit to q before an observation strictly to its east. -/
theorem last_hit {s : State} {q : Int} {N : Nat} (h₀ : s.pos.1 ≤ q)
    (he : q < (run s N).pos.1) :
    ∃ t < N, (run s t).pos.1 = q ∧ ∀ j, t ≤ j → j < N → q ≤ (run s j).pos.1 := by
  obtain ⟨t,ht,hb,ha⟩ := last_below s q h₀ N
  have hlt : t < N := by
    by_cases h : t = N
    · rw [h] at hb; omega
    · omega
  have hstep := x_step_bounds s t
  have hnext := ha (t+1) (by omega) (by omega)
  have hq : (run s t).pos.1 = q := by omega
  refine ⟨t,hlt,hq,fun j hj hj' => ?_⟩
  by_cases h : j = t
  · rw [h]; omega
  · have := ha j (by omega) (by omega); omega

/-- Break the run at the last hit of q. The final excursion pays one copy
of the additive window error C, charged to that hit; all preceding expenses
are bounded recursively at an earlier record witness. -/
theorem toll_bound {s : State} {D C : Nat}
    (h : ∀ T n : Nat, ∃ i ≤ T,
      D * ((run s (T+n)).pos.1 - (run s i).pos.1).toNat ≤ n+C)
    {q : Int} (h₀ : s.pos.1 ≤ q) (N : Nat) :
    D * ((run s N).pos.1 - q).toNat ≤ eastMass s q N + C * hits s q N := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases hb : (run s N).pos.1 ≤ q
    · rw [show ((run s N).pos.1 - q).toNat = 0 by omega,Nat.mul_zero]; omega
    obtain ⟨t,ht,hq,hstay⟩ := last_hit h₀ (Int.lt_of_not_ge hb)
    obtain ⟨i,hi,hw⟩ := h t (N-t)
    rw [show t+(N-t)=N by omega] at hw
    have he : eastMass s q i + (N-t) ≤ eastMass s q N := by
      have h1 : eastMass s q i ≤ eastMass s q t := mass_mono s _ hi
      have h2 : eastMass s q t + (N-t) ≤ eastMass s q N :=
        mass_full (s := s) (f := fun x => decide (q ≤ x)) (by omega)
          (fun j hj hj' => decide_eq_true (hstay j hj hj'))
      omega
    have hh : hits s q i + 1 ≤ hits s q N := by
      have h1 : hits s q i ≤ hits s q t := mass_mono s _ hi
      have h2 : hits s q (t+1) ≤ hits s q N := mass_mono s _ (by omega)
      have h3 : hits s q (t+1) = hits s q t + 1 := by simp [hits,mass,hq]
      omega
    have hm := Nat.mul_le_mul_left C hh
    rw [Nat.mul_add,Nat.mul_one] at hm
    have hsum := Nat.mul_le_mul_left D (show ((run s N).pos.1-q).toNat ≤
        ((run s N).pos.1-(run s i).pos.1).toNat + ((run s i).pos.1-q).toNat by omega)
    rw [Nat.mul_add] at hsum
    have hprev := ih i (by omega)
    omega

/-- Restrict the east toll to the observed slab by stopping at the first
attainment of its far edge. -/
theorem band_toll {s : State} {D C : Nat}
    (h : ∀ T n : Nat, ∃ i ≤ T,
      D * ((run s (T+n)).pos.1 - (run s i).pos.1).toNat ≤ n+C)
    {q A B : Int} {N : Nat} (h₀ : s.pos.1 ≤ A) (hq : A ≤ q) (he : B ≤ (run s N).pos.1) :
    D * (B-q).toNat ≤ band s A B N + C * hits s q N := by
  obtain ⟨m,hm,hb,hmn⟩ := least_witness (fun j => B ≤ (run s j).pos.1) N he
  have ht := toll_bound h (Int.le_trans h₀ hq) m
  have ho : eastMass s q m ≤ band s A B m := by
    apply mass_compare
    intro j hj hx
    have hw := hmn j hj
    simp only [decide_eq_true_eq] at hx ⊢
    omega
  have h1 : band s A B m ≤ band s A B N := mass_mono _ _ hm
  have h2 : hits s q m ≤ hits s q N := mass_mono _ _ hm
  have h3 := Nat.mul_le_mul_left C h2
  have h4 := Nat.mul_le_mul_left D (show (B-q).toNat ≤ ((run s m).pos.1-q).toNat by omega)
  omega

theorem band_split (s : State) {A B : Int} (hab : A < B) (N : Nat) :
    band s A B N = hits s A N + band s (A+1) B N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    unfold band hits at *
    simp only [mass]
    rw [ih]
    simp only [decide_eq_true_eq]
    split <;> split <;> split <;> omega

/-- If each of L consecutive columns costs at least D local visits, the
band containing those columns costs at least D L. -/
theorem band_floor {s : State} {N D : Nat} {B : Int} (L : Nat) (A : Int)
    (hab : A + L ≤ B)
    (hh : ∀ q, A ≤ q → q < A + L → D ≤ hits s q N) :
    D * L ≤ band s A B N := by
  induction L generalizing A with
  | zero => simp
  | succ L ih =>
    rw [band_split s (by omega : A < B) N, Nat.mul_succ]
    have h₁ := hh A (by omega) (by omega)
    have h₂ := ih (A+1) (by omega) (fun q hq hq' => hh q (by omega) (by omega))
    omega

/-- For any scale D, only a fixed additive constant is lost in requiring
D visits per half-width. Nothing is charged for time before reaching the
band, time west of its near edge, or visits after first reaching the far edge. -/
theorem slab_bound {s : State} (hf : FiniteSupport s.board) (h : ¬ PeriodicTail s)
    (D : Nat) : ∃ E : Nat, ∀ (A : Int) (L N : Nat),
      s.pos.1 ≤ A → A + 2*L ≤ (run s N).pos.1 →
        D * L ≤ band s A (A+2*L) N + E := by
  obtain ⟨C,hC⟩ := record_window_bound hf h D
  refine ⟨C*D,fun A L N h₀ he => ?_⟩
  by_cases hx : ∃ q, A ≤ q ∧ q < A+L ∧ hits s q N < D
  · obtain ⟨q,hq,hq',hh⟩ := hx
    have ht := band_toll hC h₀ hq he
    have hm := Nat.mul_le_mul_left C (Nat.le_of_lt hh)
    have hd := Nat.mul_le_mul_left D (show L ≤ (A+2*L-q).toNat by omega)
    omega
  · have hb := band_floor (s := s) (N := N) (D := D) (B := A+2*L) L A (by omega)
      (fun q hq hq' => Nat.le_of_not_lt (fun e => hx ⟨q,hq,hq',e⟩))
    omega

/-- Finite cumulative work per unit width on arbitrarily long crossed
slabs is enough. There is no assumption on time before or outside them. -/
def CheapSlabs (s : State) : Prop :=
  ∃ D : Nat, ∀ U : Nat, ∃ (A : Int) (L N : Nat), U ≤ L ∧ s.pos.1 ≤ A ∧
    A+2*L ≤ (run s N).pos.1 ∧ band s A (A+2*L) N ≤ D * L

theorem periodic_of_cheap_slabs {s : State} (hf : FiniteSupport s.board)
    (hc : CheapSlabs s) : PeriodicTail s := by
  obtain ⟨D,hD⟩ := hc
  apply Classical.byContradiction
  intro hn
  obtain ⟨E,hE⟩ := slab_bound hf hn (D+1)
  obtain ⟨A,L,N,hL,h₀,he,hb⟩ := hD (E+1)
  have ht := hE A L N h₀ he
  rw [Nat.add_mul,Nat.one_mul] at ht
  omega

#print axioms toll_bound
#print axioms band_toll
#print axioms slab_bound
#print axioms periodic_of_cheap_slabs
end LangtonsAnt.FinitePassage

