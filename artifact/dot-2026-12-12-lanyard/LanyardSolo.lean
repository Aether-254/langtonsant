import LanyardTiles

/-!
# A train with no late cheap pair leaders

When the two short leads are excluded above a threshold, the
entire sufficiently late tail consists of singletons of length
28. No greedily skipped indices remain on this suffix.
-/
namespace LangtonsAnt.Pigment.Lanyard
set_option maxHeartbeats 760000
variable {τ : Nat → Nat} {i j m n N C : Nat}

def Solitary (τ : Nat → Nat) :=
  ∃ J, ∀ i≥J, τ (i+1)≠τ i+10 ∧ τ (i+1)≠τ i+22

def Constant (τ : Nat → Nat) := ∃ J, ∀ i≥J, τ (i+1)=τ i+28

theorem Tight.constant (h : Tight τ) (b : Solitary τ) : Constant τ := by
  obtain ⟨J,a⟩ := h
  obtain ⟨K,d⟩ := b
  let m := J+K
  have one (n : Nat) (l : m≤n) : τ (cut τ n+1)=τ (cut τ n)+28 := by
    have w := d (cut τ n) (Nat.le_trans (by unfold m at l;omega) (grows τ n))
    rcases a n (by unfold m at l;omega) with c|⟨c,_⟩|⟨c,_⟩
    · exact c
    · exact False.elim (w.1 c)
    exact False.elim (w.2 c)
  have all (k : Nat) : cut τ (m+k)=cut τ m+k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have c := one (m+k) (by omega)
      change advance τ (cut τ (m+k))=cut τ m+k+1
      rw [advance,ite_eq_left (by omega),ih]
  refine ⟨cut τ m,?_⟩
  intro i v
  obtain ⟨k,rfl⟩ := Nat.le.dest v
  rw [←all k]
  exact one _ (by omega)

theorem Constant.often (h : Constant τ) : Often τ := by
  obtain ⟨J,a⟩ := h
  refine ⟨τ J,?_⟩
  intro i
  refine ⟨J+i,by omega,?_⟩
  induction i with
  | zero => simp
  | succ i ih => rw [←Nat.add_assoc,a _ (by omega : J≤J+i)];omega

#print axioms Tight.constant
#print axioms Constant.often
end LangtonsAnt.Pigment.Lanyard
