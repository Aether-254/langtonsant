import PassageFamily

/-!
# Independent shelves, shared traffic

Do not double the time horizon when adding the two ledgers. Instead,
under a putative violation each family loses strictly less than one
width unit of the next-depth charge.
-/
namespace LangtonsAnt.FinitePassage.Span
open Catalogue

private theorem scale_size {k : Nat} (hk : 0<k) :
    k ≤ chargeSize k ∧ 4*(k+1)*(2*k)*(4*k) ≤ chargeSize k*chargeSize k := by
  have hp := Nat.le_mul_of_pos_right k hk
  constructor
  · unfold chargeSize
    rw [Nat.mul_assoc];omega
  · have h : k+1 ≤ 2*k*k := by rw [Nat.mul_assoc];omega
    calc
      _ ≤ 4*(2*k*k)*(2*k)*(4*k) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))
      _ = _ := by
        unfold chargeSize
        rw [show 8=4*2 by decide]
        ac_rfl

private theorem Family.strict {N D E T k : Nat} (h : Family N D E)
    (hk : 0<k) (hN : chargeThreshold k≤N) (hfast : N<4*k*T) :
    4*(k+1)*D < 4*E+T := by
  let C := chargeSize k
  obtain ⟨hc,hm⟩ := scale_size hk
  obtain ⟨u,v,hu,hv,hl⟩ := h.deep k C hc
  have hv' : C*C*v ≤ k*N := by
    refine Nat.le_trans (Nat.mul_le_mul_left (C*C) hv) ?_
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ hN
  have hb : C*C*(u+v) ≤ 2*k*N := by
    rw [Nat.mul_add,Nat.mul_assoc 2];omega
  have hs : 4*(k+1)*(u+v) < T := by
    apply Nat.lt_of_mul_lt_mul_left (a := C*C)
    rw [Nat.mul_left_comm]
    calc
      _ ≤ 4*(k+1)*(2*k*N) := Nat.mul_le_mul_left _ hb
      _ < 4*(k+1)*(2*k*(4*k*T)) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hfast (by omega))
          (by omega)
      _ = 4*(k+1)*(2*k)*(4*k)*T := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ hm
  rw [Nat.mul_assoc] at hs ⊢
  omega

/-- Combined counts in any two families sharing a clipped flux bound. -/
theorem charge {N D E F G k : Nat} (h : Family N D E) (h' : Family N F G)
    (hf : 4*(E+G)≤N+1+2*(D+F)) (hN : chargeThreshold k≤N) : 4*k*(D+F)≤N := by
  by_cases hh : 4*k*(D+F)≤N
  · exact hh
  have hk : 0<k := Nat.pos_of_ne_zero (by intro he; simp [he] at hh)
  have he := h.strict hk hN (Nat.lt_of_not_le hh)
  have hg := h'.strict hk hN (Nat.lt_of_not_le hh)
  rw [Nat.mul_succ 4 k,Nat.add_mul] at he hg
  rw [Nat.mul_add]
  omega

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.charge
