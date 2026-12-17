import LanyardCuts

/-!
# Unpaid prefixes cannot hide unbounded surpluses

The last incomplete block costs at most eighteen units.
In particular cofinal upper bounds control every index,
even when the bounded observations land inside blocks.
-/
namespace LangtonsAnt.Pigment.Lanyard
set_option maxHeartbeats 760000
variable {τ : Nat → Nat} {i j m n N C : Nat}

theorem Tariff.bound (a : Tariff τ) (h : i≤j) : pay τ i≤pay τ j+18 := by
  have aux (n : Nat) : ∀ i, i≤j → j≤i+n → pay τ i≤pay τ j+18 := by
    induction n with
    | zero => intro i e y;rw [show i=j by omega];omega
    | succ n ih =>
      intro i e y
      by_cases w : j<advance τ i
      · exact a.debt i j e w
      have k := step τ i
      exact Int.le_trans (a.closed i) (ih (advance τ i) (by omega) (by omega))
  exact aux j i h (by omega)

theorem Tariff.ceiling (a : Tariff τ) (h : Often τ) :
    ∃ C : Nat, ∀ i, pay τ i≤(C:Int) := by
  obtain ⟨C,b⟩ := h
  refine ⟨C+18,?_⟩
  intro i
  obtain ⟨j,l,m⟩ := b i
  have w := a.bound l
  unfold pay at w ⊢;omega

theorem Tariff.maximum (a : Tariff τ) (h : Often τ) :
    ∃ N, ∀ i, pay τ (cut τ i)≤pay τ (cut τ N) := by
  obtain ⟨C,b⟩ := a.ceiling h
  let Has (d : Nat) := ∃ n, pay τ (cut τ n)+d=(C:Int)
  have s : ∃ d, Has d :=
    ⟨((C:Int)-pay τ (cut τ 0)).toNat,0,by have w := b (cut τ 0);omega⟩
  obtain ⟨d,⟨n,e⟩,m⟩ := exists_first_nat Has s
  refine ⟨n,?_⟩
  intro i
  have g := b (cut τ i)
  apply Int.le_of_not_gt
  intro l
  exact m ((C:Int)-pay τ (cut τ i)).toNat (by omega) ⟨i,by omega⟩

#print axioms Tariff.bound
#print axioms Tariff.ceiling
#print axioms Tariff.maximum
end LangtonsAnt.Pigment.Lanyard
