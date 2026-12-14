import PowerFan

/-!
# Packing by dyadic groups of rank gaps

For each gap d, a witness can serve at most d+1 distinct anchors. In each
dyadic group h,...,2h-1, covering 2D anchors therefore costs at least D
distinct points. No injectivity between different offshoots is required.
-/

namespace LangtonsAnt.RangePower

def slab (A : List Point) (u v : Int) :=
  A.filter (fun p => decide (u < p.1 ∧ p.1 ≤ v))

def level (A : List Point) (g : Point → Nat) (d : Nat) :=
  A.filter (fun p => decide (g p = d))

private def below (A : List Point) (g : Point → Nat) (d : Nat) :=
  (A.filter (fun p => decide (g p < d))).length

private theorem below_step (A : List Point) (g : Point → Nat) (d : Nat) :
    below A g (d+1) = below A g d + (level A g d).length := by
  unfold below level
  induction A with
  | nil => rfl
  | cons p A ih =>
    simp only [List.filter_cons,decide_eq_true_eq]
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

variable {A : List Point} {D h S W : Nat} {g : Point → Nat} {f : Nat → Point}

private theorem group_cost (cost : ∀ d, d < D → 2*D ≤ (level A g d).length*(d+1))
    (hh : 0<h) (hhD : 2*h ≤ D) : below A g h + D ≤ below A g (2*h) := by
  have prefix_cost (t : Nat) (ht : t ≤ h) :
      h*below A g h + D*t ≤ h*below A g (h+t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have ht' := ih (by omega)
      have hi := Nat.le_trans (cost (h+t) (by omega))
        (Nat.mul_le_mul_left _ (show h+t+1 ≤ 2*h by omega))
      rw [Nat.mul_comm _ (2*h), Nat.mul_assoc] at hi
      rw [← Nat.add_assoc,below_step,Nat.mul_add h,Nat.mul_succ D]
      omega
  have hc := prefix_cost h (Nat.le_refl _)
  rw [Nat.mul_comm D h,← Nat.mul_add,show h+h=2*h by omega] at hc
  exact Nat.le_of_mul_le_mul_left hc hh

theorem dyadic_cost (cost : ∀ d, d < 2^S → 2*2^S ≤ (level A g d).length*(d+1)) :
    S*2^S ≤ A.length := by
  have aux (s : Nat) (hs : s ≤ S) : s*2^S ≤ below A g (2^s) := by
    induction s with
    | zero => simp
    | succ s ih =>
      have hu : 2*2^s ≤ 2^S := by
        rw [Nat.mul_comm,← Nat.pow_succ]
        exact Nat.pow_le_pow_right (by decide) hs
      have hc := group_cost cost (Nat.pow_pos (by decide)) hu
      rw [Nat.succ_mul,Nat.pow_succ,Nat.mul_comm (2^s) 2]
      exact Nat.le_trans (Nat.add_le_add_right (ih (by omega)) _) hc
  exact Nat.le_trans (aux S (Nat.le_refl _)) (List.length_filter_le _ _)

theorem Ladder.gap_cost (h : Ladder f (4*D))
    (hspan : weight (f (4*D)) - weight (f 0) < W)
    (ho : ∀ i, i ≤ 4*D → Offshoot A (f i) W) (d : Nat) (hd : d<D) :
    2*D ≤ (level (slab A (f 0).1 (f (4*D)).1) (gap f (4*D)) d).length*(d+1) := by
  let B := level (slab A (f 0).1 (f (4*D)).1) (gap f (4*D)) d
  let cover := fun q => (List.range (d+1)).map (fun t => rx f (4*D) q+t-(D+1))
  have hs : List.range (2*D) ⊆ B.flatMap cover := by
    intro j hj
    have hj' := List.mem_range.mp hj
    obtain ⟨q,hq,hx,hy,hg,hl,hu⟩ := h.realize hspan (i:=D+j) (by omega) (by omega)
      (ho _ (by omega)) hd
    have hb : q ∈ B := List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨hq,decide_eq_true ⟨hx,hy⟩⟩,decide_eq_true hg⟩
    unfold gap at hg
    exact List.mem_flatMap.mpr ⟨q,hb,List.mem_map.mpr
      ⟨D+j+1-rx f (4*D) q,List.mem_range.mpr (by omega),by omega⟩⟩
  have hh := List.nodup_range.length_le_of_subset hs
  simp only [cover,List.length_range,List.length_flatMap,List.length_map,
    List.map_const',List.sum_replicate_nat] at hh
  exact hh

theorem Ladder.block (h : Ladder f (4*2^S))
    (ho : ∀ i, i ≤ 4*2^S → Offshoot A (f i) (S*2^S)) :
    (S*2^S : Nat) ≤ weight (f (4*2^S)) - weight (f 0) ∨
      S*2^S ≤ (slab A (f 0).1 (f (4*2^S)).1).length := by
  by_cases hi : weight (f (4*2^S)) - weight (f 0) < (S*2^S : Nat)
  · exact Or.inr (dyadic_cost (h.gap_cost hi ho))
  · exact Or.inl (Int.le_of_not_gt hi)

end LangtonsAnt.RangePower
