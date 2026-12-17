import LanyardBalance

/-!
# Exact eventual tiling or divergent excess

Tiling starts at the boundary of an actual settled block in
the deterministic parse from index zero. This is stronger than
a cofinal list of isolated cheap blocks.
-/
namespace LangtonsAnt.Pigment.Lanyard
set_option maxHeartbeats 760000
variable {τ : Nat → Nat} {i j m n N C : Nat}

theorem Tariff.tight (a : Tariff τ) (h : Often τ) : Tight τ := by
  obtain ⟨J,b⟩ := a.maximum h
  have v (k : Nat) : pay τ (cut τ J)≤pay τ (cut τ (J+k)) := by
    induction k with
    | zero => exact Int.le_refl _
    | succ k ih => exact Int.le_trans ih (a.closed _)
  refine ⟨J,?_⟩
  intro n l
  obtain ⟨k,rfl⟩ := Nat.le.dest l
  apply a.exactTile
  exact Int.le_antisymm (a.closed _) (Int.le_trans (b (J+k+1)) (v k))

theorem Tight.flat (h : Tight τ) : ∃ J, ∀ n≥J, pay τ (cut τ n)=pay τ (cut τ J) := by
  obtain ⟨J,a⟩ := h
  refine ⟨J,?_⟩
  intro n l
  obtain ⟨k,rfl⟩ := Nat.le.dest l
  clear l
  induction k with
  | zero => rfl
  | succ k ih => exact (a _ (by omega : J≤J+k)).settled.symm.trans ih

theorem Tight.often (h : Tight τ) : Often τ := by
  obtain ⟨J,a⟩ := h.flat
  refine ⟨τ (cut τ J),?_⟩
  intro j
  refine ⟨cut τ (J+j),Nat.le_trans (by omega) (grows τ (J+j)),?_⟩
  have w := a (J+j) (by omega)
  unfold pay at w;omega

theorem Tariff.iff (a : Tariff τ) : Often τ ↔ Tight τ := ⟨a.tight,Tight.often⟩

theorem dichotomy (a : Tariff τ) :
    Tight τ ∨ ∀ C : Nat, ∃ J, ∀ i≥J, 28*i+C<τ i := by
  by_cases h : Tight τ
  · exact .inl h
  right
  intro C
  apply Classical.byContradiction
  intro b
  apply h
  apply a.tight
  refine ⟨C,?_⟩
  intro J
  apply Classical.byContradiction
  intro m
  exact b ⟨J,fun i l => Nat.lt_of_not_ge fun w => m ⟨i,l,w⟩⟩

#print axioms Tariff.tight
#print axioms Tight.flat
#print axioms Tight.often
#print axioms Tariff.iff
#print axioms dichotomy
end LangtonsAnt.Pigment.Lanyard
