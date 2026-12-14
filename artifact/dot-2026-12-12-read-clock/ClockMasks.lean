import ClockCross

/-!
# Four possible sharp moduli for a nonempty Boolean cost

Only square populations 0,1,2,3,4 can occur. Exactly one of
4,8,12,16 is the greatest possible modulus. All four occur.
-/
namespace LangtonsAnt.ReadClock

def population (B : Board) (x y : Int) : Int :=
  mask B (x,y) + mask B (x+1,y) + mask B (x,y+1) + mask B (x+1,y+1)

private def Seen (B : Board) (k : Int) : Prop := ∃ x y, population B x y = k

private theorem bound (B : Board) (x y : Int) :
    mask B (x,y) ≤ population B x y ∧ 0 ≤ population B x y ∧ population B x y ≤ 4 := by
  have binary (p : Point) : mask B p = 0 ∨ mask B p = 1 := by unfold mask;split <;> omega
  have := binary (x,y)
  have := binary (x+1,y)
  have := binary (x,y+1)
  have := binary (x+1,y+1)
  unfold population
  omega

private theorem factor {B : Board} {k m : Int} (hk : Seen B k) (h : SquareRule m (mask B)) :
    m ∣ 4*k := by
  obtain ⟨x,y,rfl⟩ := hk
  exact h x y

private theorem excluded {B : Board} {k : Int} (hk : ¬ Seen B k) (x y : Int) :
    population B x y ≠ k := fun h => hk ⟨x,y,h⟩

theorem four_options {B : Board} (hb : ∃ p, B p = true) :
    Exact B 4 ∨ Exact B 8 ∨ Exact B 12 ∨ Exact B 16 := by
  by_cases h₁ : Seen B 1
  · exact Or.inl ⟨mask_four _,fun _ h => factor h₁ h⟩
  by_cases h₃ : Seen B 3
  · by_cases h₂ : Seen B 2
    · exact Or.inl ⟨mask_four _,fun _ h =>
        carry (Int.dvd_sub (factor h₃ h) (factor h₂ h)) (by decide)⟩
    by_cases h₄ : Seen B 4
    · exact Or.inl ⟨mask_four _,fun _ h =>
        carry (Int.dvd_sub (factor h₄ h) (factor h₃ h)) (by decide)⟩
    refine Or.inr (Or.inr (Or.inl ⟨?_,fun _ h => factor h₃ h⟩))
    intro x y
    have := bound B x y
    have := excluded h₁ x y
    have := excluded h₂ x y
    have := excluded h₄ x y
    change (12:Int) ∣ 4 * population B x y
    apply Int.dvd_of_emod_eq_zero
    omega
  by_cases h₂ : Seen B 2
  · refine Or.inr (Or.inl ⟨?_,fun _ h => factor h₂ h⟩)
    intro x y
    have := bound B x y
    have := excluded h₁ x y
    have := excluded h₃ x y
    change (8:Int) ∣ 4 * population B x y
    apply Int.dvd_of_emod_eq_zero
    omega
  have hv (x y : Int) : population B x y = 0 ∨ population B x y = 4 := by
    have := bound B x y
    have := excluded h₁ x y
    have := excluded h₂ x y
    have := excluded h₃ x y
    omega
  obtain ⟨⟨x,y⟩,hp⟩ := hb
  have h₄ : Seen B 4 := by
    refine ⟨x,y,?_⟩
    have hpos := (bound B x y).1
    rw [show mask B (x,y) = 1 by simp [mask,hp]] at hpos
    have := hv x y
    omega
  refine Or.inr (Or.inr (Or.inr ⟨?_,fun _ h => factor h₄ h⟩))
  intro u v
  change (16:Int) ∣ 4 * population B u v
  apply Int.dvd_of_emod_eq_zero
  have := hv u v
  omega

theorem constant_population {B : Board} {k : Int} (h : ∀ x y, population B x y = k) :
    Exact B (4*k) := by
  refine ⟨?_,fun _ hh => factor ⟨0,0,h _ _⟩ hh⟩
  intro x y
  change 4*k ∣ 4*population B x y
  rw [h]
  exact Int.dvd_refl _

/-- Repeat a 2×2 label pattern in both directions. -/
def tile (B : Board) (q : Point) : Bool := B (q.1%2,q.2%2)

theorem sharp_tile (B : Board) : Exact (tile B) (4 * population B 0 0) := by
  apply constant_population
  intro x y
  have hx : x%2=0 ∨ x%2=1 := by omega
  have hy : y%2=0 ∨ y%2=1 := by omega
  have hu : (x+1)%2=1-x%2 := by omega
  have hv : (y+1)%2=1-y%2 := by omega
  rcases hx with hx|hx <;> rcases hy with hy|hy <;>
    simp [population,mask,tile,hu,hv,hx,hy] <;> omega

theorem all_options :
    (∃ B, Exact B 4) ∧ (∃ B, Exact B 8) ∧ (∃ B, Exact B 12) ∧ (∃ B, Exact B 16) := by
  have fill (k : Int) := sharp_tile (fun q => decide (q.1+2*q.2 < k))
  exact ⟨⟨_,fill 1⟩,⟨_,fill 2⟩,⟨_,fill 3⟩,⟨_,fill 4⟩⟩

end LangtonsAnt.ReadClock
