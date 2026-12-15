import RibbonLensPrefix

/-!
# Using integrality to omit a fourth phase for bounded lengths

The four remaining scores would each have to change by 24 times
the population difference. For n≤520 each phase has at most 20
marks. The difference is even, so in fact it must vanish.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens

open Signal Spectrum

variable {f g : Nat → Bool} {n : Nat}

theorem cost_bounds (f : Nat → Bool) (n p : Nat) :
    cost f n p≤marks p n+count f 0 n ∧ count f 0 n≤marks p n+cost f n p := by
  unfold marks
  induction n with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ n ih =>
    rw [cost_succ,count_succ,count_succ,Nat.zero_add,price]
    cases f n <;> cases pulse (p+n) <;> simp <;> omega

theorem mass100 (he : ∀ p<100, cost f n p=cost g n p) (hn : n≤520) :
    count f 0 n=count g 0 n := by
  have h₁ := population f n (p:=0) (x:=0) (by decide)
  have h₂ := population g n (p:=0) (x:=0) (by decide)
  rw [he 0 (by decide)] at h₁
  have h₃ := cost_bounds f n 100
  have h₄ := cost_bounds g n 100
  have h₅ := fill he 0 (by decide)
  have h₆ := marks_add 100 n (520-n)
  rw [Nat.add_sub_of_le hn] at h₆
  have h₇ := whole (by decide : 104∣520) 100
  rw [Nat.zero_add] at h₅
  omega

theorem prefix100 (hn : n≤520) :
    (∀ p<100, cost f n p=cost g n p) ↔ Balanced (hist f n) (hist g n) :=
  ⟨fun he => full_kernel (complete he (mass100 he hn)),fun h p _ => h.scores p⟩

theorem hist_short (f : Nat → Bool) (hn : n≤104) {i : Nat} (hi : i<104) :
    hist f n i=if i<n ∧ f i=true then 1 else 0 := by
  induction n with
  | zero => simp [hist,count_zero]
  | succ n ih =>
    rw [hist_succ,ih (by omega),bit,Nat.mod_eq_of_lt (by omega : n<104),Nat.mod_eq_of_lt hi]
    by_cases he : n=i
    · subst n;cases f i <;> simp
    simp [he,show i<n+1 ↔ i<n by omega]

theorem recover (hn : n≤104) (hf : Holes (hist f n))
    (he : ∀ p<100, cost f n p=cost g n p) : ∀ i<n, f i=g i := by
  have hh := ((prefix100 (by omega : n≤520)).mp he).unique hf
  intro i hi
  have hi' : i<104 := by omega
  have hx := congrFun hh i
  rw [hist_short f hn hi',hist_short g hn hi'] at hx
  cases h₁ : f i <;> cases h₂ : g i <;> simp [h₁,h₂,hi] at hx <;> rfl

theorem arbitrary100 (hn : n≤100) (he : ∀ p<100, cost f n p=cost g n p) :
    ∀ i<n, f i=g i := by
  apply recover (by omega) _ he
  intro r hr
  refine ⟨25,?_⟩
  rw [hist_short f (by omega) (by omega),ite_eq_right (by omega)]

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.cost_bounds
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.mass100
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.prefix100
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.hist_short
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.recover
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.arbitrary100
