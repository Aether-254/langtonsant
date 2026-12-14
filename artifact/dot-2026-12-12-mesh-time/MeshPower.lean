import MeshMixed

/-!
# Explicit rates at gaps 5, 7, 9 and 11
-/

namespace LangtonsAnt.Picket.Mesh

noncomputable section

variable {s : State} {D : Int → Prop} {m : Nat}

def scale (m : Nat) : Nat :=
  if m=0 then 161 else if m=1 then 6743 else if m=2 then 5700 else 5154

set_option maxRecDepth 8192 in
private theorem numerals (hm : m≤3) (hp : m≠0) :
    25830*(3444^m*3445)≤(scale m)^(m+2) := by
  have : m=1 ∨ m=2 ∨ m=3 := by omega
  rcases this with rfl|rfl|rfl <;> decide

set_option maxRecDepth 8192 in
theorem polynomial (hm : m≤3) (K M : Nat) :
    deadline m K M ≤ (scale m*(K+M+1))^(m+2) := by
  let T := 861*K+817*(M+1)
  let V := K+M+1
  have h₀ : 30*T+27 ≤ 25830*V := by unfold T V;omega
  have h₁ : 4*T+1 ≤ 3444*V := by unfold T V;omega
  have h₂ : K+(4*T+1) ≤ 3445*V := by unfold T V;omega
  unfold deadline charge
  split
  · rename_i he
    subst m
    calc
      _ ≤ 25830*V*V := Nat.mul_le_mul h₀ (by unfold V;omega)
      _ = 25830*V^2 := by rw [Nat.mul_assoc,Nat.pow_two]
      _ ≤ 161^2*V^2 := Nat.mul_le_mul_right _ (by decide)
      _ = _ := (Nat.mul_pow 161 V 2).symm
  · rename_i he
    calc
      _ ≤ 25830*V*((3444*V)^m*(3445*V)) :=
        Nat.mul_le_mul h₀ (Nat.mul_le_mul (Nat.pow_le_pow_left h₁ _) h₂)
      _ = (25830*(3444^m*3445))*V^(m+2) := by
        rw [Nat.mul_pow,Nat.mul_mul_mul_comm (3444^m) (V^m) 3445 V,
          Nat.mul_mul_mul_comm 25830 V,Nat.mul_comm V (V^m*V)]
        rfl
      _ ≤ (scale m)^(m+2)*V^(m+2) := Nat.mul_le_mul_right _ (numerals hm he)
      _ = _ := (Nat.mul_pow (scale m) V (m+2)).symm

/-- Any board. K counts visits with multiplicity, M only distinct
initially black queried cells. -/
theorem rate (s : State) (n : Nat) (h : Spaced D (5+2*m)) (hm : m≤3) :
    n < (scale m*(visits Prod.fst D s n+(ink s n).length+1))^(m+2) ∧
    n < (scale m*(visits Prod.snd D s n+(ink s n).length+1))^(m+2) := by
  have ⟨hx,hy⟩ := paid s n h hm
  exact ⟨Nat.lt_of_lt_of_le hx (polynomial hm _ _),Nat.lt_of_lt_of_le hy (polynomial hm _ _)⟩

theorem growth (hf : FiniteSupport s.board) :
    ∃ M : Nat, ∀ m, m≤3 → ∀ K n : Nat, (scale m*(K+M+1))^(m+2)≤n →
      ∀ D, Spaced D (5+2*m) →
        K<visits Prod.fst D s n ∧ K<visits Prod.snd D s n := by
  obtain ⟨seed,hs⟩ := hf
  exact ⟨seed.length,fun _ hm K _ hn => force hs hm (Nat.le_trans (polynomial hm K _) hn)⟩

theorem modular (hf : FiniteSupport s.board) :
    ∃ M : Nat, ∀ m, m≤3 → ∀ K n : Nat, (scale m*(K+M+1))^(m+2)≤n →
      ∀ g : Nat, 0<g → g≤5+2*m → ∀ j : Int,
        K<visits Prod.fst (fun x => x%g=j%g) s n ∧
        K<visits Prod.snd (fun y => y%g=j%g) s n := by
  obtain ⟨M,hM⟩ := growth hf
  exact ⟨M,fun _ hm _ _ hn _ hg hu j =>
    hM _ hm _ _ hn _ ((Spaced.residue hg j).mono hu)⟩

end
end LangtonsAnt.Picket.Mesh
