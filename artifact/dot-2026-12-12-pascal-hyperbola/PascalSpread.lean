import PascalCenter

/-!
# Hyperbolic spread for every time window

A rectangular count bounds the cost of passing from the peak to the
whole interval. The final product is measured at a single site, not
at independently chosen coordinate extrema.
-/

namespace LangtonsAnt.RangePower.Pascal
open Mouth.Pocket.Ten (rangeSize trace)
open Mouth.Pocket.Ten.Track (seen_mem)
noncomputable section

private theorem low (a b : Nat) (h : b≤a) : 2*(a*b) ≤ a*a+b*b := by
  have ht := Nat.mul_le_mul_left (a-b) h
  rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm b a] at ht
  have ha := Nat.mul_le_mul_left a h
  omega

private theorem double (a b : Nat) : 2*(a*b) ≤ a^2+b^2 := by
  rw [Nat.pow_two,Nat.pow_two]
  by_cases h : b≤a
  · exact low a b h
  · rw [Nat.mul_comm a b,Nat.add_comm];exact low b a (by omega)

private theorem combine {e f R : Nat} (he : e^2≤25*R) (hf : f^2≤16*R) :
    (e+f)^2 ≤ 81*R := by
  have h := double (4*e) (5*f)
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_mul_mul_comm 4 e 5 f] at h
  rw [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm f e,
    ←Nat.pow_two e,←Nat.pow_two f]
  omega

private theorem small (d : Nat) : (2*d+3)^2 ≤ 16*2^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    by_cases h : d≤2
    · match d with
      | 0 | 1 | 2 => decide
      | _+3 => omega
    have hh := Nat.mul_le_mul_left d (by omega : 3≤d)
    rw [Nat.mul_comm d 3] at hh
    rw [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_mul_mul_comm 2 d 2 d,
      Nat.mul_assoc 2 d 3,Nat.mul_comm d 3] at ih
    rw [show 2*(d+1)+3=2*d+5 by omega,Nat.pow_two,Nat.add_mul,Nat.mul_add,
      Nat.mul_mul_mul_comm 2 d 2 d,Nat.mul_assoc 2 d 5,Nat.mul_comm d 5,Nat.pow_succ]
    omega

theorem bits {n R e : Nat} (hn : 0<n) (he : e^2 ≤ 25*R) (h : n ≤ 2*R*(2*R)*2^e) :
    n.log2^2 ≤ 81*R := by
  have hr : R≠0 := by intro hz;simp [hz] at h;omega
  let d := R.log2
  have hd : R<2^(d+1) := (Nat.log2_lt hr).mp (Nat.lt_succ_self _)
  have hl : 2*R<2^(d+2) := by
    rw [Nat.pow_succ _ (d+1),Nat.mul_comm];omega
  have hh := Nat.mul_lt_mul_of_pos_right (Nat.mul_self_lt_mul_self_iff.mpr hl)
    (Nat.pow_pos (n:=e) (by decide : 0<2))
  rw [←Nat.pow_add,←Nat.pow_add] at hh
  have ht := (Nat.log2_lt (Nat.ne_of_gt hn)).mpr (Nat.lt_of_le_of_lt h hh)
  apply Nat.le_trans (Nat.pow_le_pow_left (by omega : n.log2≤e+(2*d+3)) 2)
  exact combine he (Nat.le_trans (small d)
    (Nat.mul_le_mul_left _ ((Nat.le_log2 hr).mp (Nat.le_refl _))))

variable {s : State} {c : Point} {n R : Nat}

theorem bounded (h : ∀ p∈sites s n, spread c p≤R) : n.log2^2 ≤ 81*R := by
  by_cases hn : 0<n
  · obtain ⟨q,hq,e,he,hr⟩ := pivot s hn c
    exact bits hn (Nat.le_trans hr (Nat.mul_le_mul_left _ (h q hq)))
      (Nat.le_trans he (Nat.mul_le_mul_right _ (box_bound h)))
  · simp [show n=0 by omega]

theorem attained (s : State) (c : Point) (hn : 0<n) :
    ∃ i<n, n.log2^2 ≤ 81*spread c (run s i).pos := by
  by_cases h : n.log2^2=0
  · exact ⟨0,hn,by rw [h];omega⟩
  apply Classical.byContradiction
  intro hu
  let R := (n.log2^2-1)/81
  have ht : ∀ p∈sites s n, spread c p≤R := by
    intro p hp
    obtain ⟨i,hi,hp'⟩ := seen_mem.mp hp
    have hh : ¬ n.log2^2 ≤ 81*spread c p := by
      intro he
      exact hu ⟨i,hi,by change _ ≤ 81*spread c (trace s i);rwa [hp']⟩
    unfold R;omega
  have := bounded ht
  unfold R at this
  omega

theorem window_spread (s : State) (c : Point) (t : Nat) (hn : 0<n) :
    ∃ i<n, n.log2^2 ≤ 81*spread c (run s (t+i)).pos := by
  obtain ⟨i,hi,hh⟩ := attained (run s t) c hn
  exact ⟨i,hi,by rwa [run_add]⟩

end
end LangtonsAnt.RangePower.Pascal
