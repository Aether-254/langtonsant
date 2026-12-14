import SlabEstimate

/-!
# Relative anti-concentration on all higher rows

The cut may lie anywhere above the original base, and any finite set
of consecutive upper rows is allowed. The bounds depend on total
upper queries and upper leaks only, not on time below the opening.
-/

namespace LangtonsAnt.Mouth.Local
noncomputable section

variable {X Y Z : Int} {s : State} {n W H m k K r : Nat}

def outside (X Y : Int) (W : Nat) := tally (fun p => Y≤p.2 ∧ beyond X W p)

theorem clear (h : ∀ i, i<n → Y≤(run s i).pos.2 →
    X≤(run s i).pos.1 ∧ (run s i).pos.1<X+W) :
    outside X Y W s n = 0 := by
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i hi
  obtain ⟨hm,he⟩ := List.mem_filter.mp hi
  have hh := @of_decide_eq_true _ (Classical.propDecidable _) he
  change Y≤(run s i).pos.2 ∧ beyond X W (run s i).pos at hh
  have := h i (List.mem_range.mp hm) hh.1
  unfold beyond at hh
  omega

theorem outside_le (X : Int) (W H : Nat) (s : State) (n : Nat) (hz : Y≤Z) :
    leaks X Z W H s n ≤ outside X Y W s n :=
  tally_mono (by intro p; unfold zone beyond; omega) s n

theorem upper_pressure (hm : 0<m) (hz : Y≤Z) (hK : outside X Y W s n≤K) :
    m*(crossings Z s n+1) ≤ 3*upper Y s n + cost W m*(K+1) := by
  have hl := Nat.le_trans (outside_le X W (radius W m) s n hz) hK
  have := pressure_plus hm (Nat.le_refl _) hl
  have := slab_le Z (radius W m) s n
  have := upper_mono s n hz
  omega

theorem upper_row (hm : 0<m) (hz : Y≤Z) (hK : outside X Y W s n≤K) :
    m*(tally (fun p => p.2=Z) s n+1) ≤ 6*upper Y s n + 2*(cost W m*(K+1)) := by
  have hl := upper_pressure hm hz hK
  have hu := upper_pressure hm (Z:=Z+1) (by omega) hK
  have hv := row_balance Z s n
  have hi : initial Z s≤1 := by unfold initial; split <;> omega
  have he := Nat.mul_le_mul_left m (show tally (fun p => p.2=Z) s n+1 ≤
      (crossings Z s n+1) + (crossings (Z+1) s n+1) by omega)
  rw [Nat.mul_add m (crossings Z s n+1)] at he
  omega

theorem upper_band (hm : 0<m) (hz : Y≤Z) (hK : outside X Y W s n≤K) (r : Nat) :
    m*(slab Z r s n + r) ≤ r*(6*upper Y s n + 2*(cost W m*(K+1))) := by
  induction r with
  | zero =>
    have he : slab Z 0 s n=0 := tally_empty (by intro p; unfold zone; omega) s n
    rw [he]
    omega
  | succ r ih =>
    have hr := upper_row hm (Z:=Z+r) (by omega) hK
    rw [slab_succ,show slab Z r s n + tally (fun p => p.2=Z+r) s n + (r+1) =
      (slab Z r s n+r) + (tally (fun p => p.2=Z+r) s n+1) by omega,
      Nat.mul_add,Nat.succ_mul]
    omega

theorem sparse_cut (hk : 0<k) (hz : Y≤Z)
    (ha : cost W (4*k) * (outside X Y W s n + 1) ≤ upper Y s n) :
    k*(crossings Z s n+1) ≤ upper Y s n := by
  have := upper_pressure (m:=4*k) (by omega) hz (Nat.le_refl (outside X Y W s n))
  rw [Nat.mul_assoc] at this
  omega

theorem sparse_band (hk : 0<k) (hr : 0<r) (hz : Y≤Z)
    (ha : cost W (8*(r*k)) * (outside X Y W s n + 1) ≤ upper Y s n) :
    k*(slab Z r s n+r) ≤ upper Y s n := by
  have he := upper_band (m:=8*(r*k)) (by have := Nat.mul_pos hr hk; omega)
    hz (Nat.le_refl (outside X Y W s n)) r
  rw [Nat.mul_assoc 8,Nat.mul_assoc r k] at he
  have hu := Nat.mul_le_mul_left r (show 6*upper Y s n +
    2*(cost W (8*(r*k))*(outside X Y W s n+1)) ≤ 8*upper Y s n by omega)
  rw [Nat.mul_left_comm r 8] at hu
  exact Nat.le_of_mul_le_mul_left (by omega) hr

theorem strip_band (h : ∀ i, i<n → Y≤(run s i).pos.2 →
    X≤(run s i).pos.1 ∧ (run s i).pos.1<X+W)
    (hk : 0<k) (hr : 0<r) (hz : Y≤Z) (ha : cost W (8*(r*k)) ≤ upper Y s n) :
    k*(slab Z r s n+r) ≤ upper Y s n := by
  exact sparse_band (X:=X) (W:=W) hk hr hz (by rw [clear h,Nat.zero_add,Nat.mul_one]; exact ha)

theorem forced_leak (hk : 0<k) (hz : Y≤Z)
    (hh : upper Y s n < k * crossings Z s n)
    (ha : 2*cost W (4*k) ≤ upper Y s n) (X : Int) :
    upper Y s n < 2*(cost W (4*k)*outside X Y W s n) := by
  have he := upper_pressure (m:=4*k) (by omega) hz (Nat.le_refl (outside X Y W s n))
  rw [Nat.mul_assoc,Nat.mul_succ k,Nat.mul_succ (cost W (4*k))] at he
  omega

end
end LangtonsAnt.Mouth.Local
