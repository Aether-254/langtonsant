import QuietUnionRank

/-!
# Why rank union is the hue-wise maximum

Within a single observation the positive rank bits form an
initial segment. Logical OR preserves that property. It follows
that concatenating observations takes the maximum separately
in each hue, not a single maximum after adding all hues.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankUnion
open RangePower.Root.Phase (Hue part total)
open RankClip (over)
noncomputable section

variable {s : State} {E F : List View} {e : View} {C : Hue} {i j k : Nat}
variable {f : Nat → Nat}

theorem lower_bit (h : Sound s e) (hj : 0<j) (hk : j≤k)
    (hb : bit s e C k i=1) : bit s e C j i=1 := by
  by_cases he : j=k
  · rwa [he]
  obtain ⟨_,hm,ha,hz⟩ := bit_one.mp hb
  have hs := RankEdge.separated h.1 h.2 C hj (by omega : j<k) hm
  dsimp only at hs
  exact bit_one.mpr ⟨hj,Nat.le_trans hk hm,by omega,by omega⟩

theorem lower (h : Valid s E) (hj : 0<j) (hk : j≤k)
    (hm : mask s E C k i=1) : mask s E C j i=1 := by
  obtain ⟨e,he,hb⟩ := mask_one.mp hm
  exact mask_one.mpr ⟨e,he,lower_bit (h _ he) hj hk hb⟩

theorem units (hh : ∀ r, f r≤1) (k : Nat) : over f k≤k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.add_le_add ih (hh _)

theorem full_stack (hh : ∀ r, 0<r → r≤j → f r=1) : over f j=j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [over,ih (fun r hr hl => hh _ hr (by omega)),hh _ (by omega) (by omega)]

theorem extends_to (f : Nat → Nat) (hk : j≤k) : over f j≤over f k := by
  induction k with
  | zero => exact Nat.le_of_eq (by rw [show j=0 by omega])
  | succ k ih =>
    by_cases he : j=k+1
    · exact Nat.le_of_eq (by rw [he])
    rw [over]
    have := ih (by omega)
    omega

theorem stack (h : Valid s E) (hj : 0<j) :
    mask s E C j i=1 ↔ j≤load s E C i := by
  constructor
  · intro hm
    have he := full_stack (f:=fun r => mask s E C r i) (j:=j) (fun _ hr hl => lower h hr hl hm)
    exact Nat.le_trans (Nat.le_of_eq he.symm) (extends_to _ (rank h hm).2.1)
  intro hh
  apply Classical.byContradiction
  intro hn
  have ht (k : Nat) : over (fun r => mask s E C r i) k<j := by
    induction k with
    | zero => exact hj
    | succ k ih =>
      by_cases he : k+1<j
      · exact Nat.lt_of_le_of_lt (units (fun _ => binary _ _ _ _ _) _) he
      have hw : mask s E C (k+1) i≠1 := fun hm => hn (lower h hj (by omega) hm)
      have := binary s E C (k+1) i
      rw [over,show mask s E C (k+1) i=0 by omega,Nat.add_zero]
      exact ih
  exact Nat.not_lt_of_ge hh (ht _)

theorem ext {a b : Nat} (hh : ∀ j, 0<j → (j≤a ↔ j≤b)) : a=b := by
  by_cases ha : a<b
  · have := (hh b (by omega)).mpr (Nat.le_refl _)
    omega
  by_cases hb : b<a
  · have := (hh a (by omega)).mp (Nat.le_refl _)
    omega
  omega

theorem merge (hE : Valid s E) (hF : Valid s F) (C : Hue) (i : Nat) :
    load s (E++F) C i=max (load s E C i) (load s F C i) := by
  apply ext
  intro j hj
  have he : mask s (E++F) C j i=1 ↔ mask s E C j i=1 ∨ mask s F C j i=1 := by
    simp only [mask_one,List.mem_append]
    constructor
    · rintro ⟨e,hh,hb⟩
      exact hh.elim (fun hp => Or.inl ⟨_,hp,hb⟩) (fun hp => Or.inr ⟨_,hp,hb⟩)
    rintro (⟨e,hh,hb⟩|⟨e,hh,hb⟩)
    · exact ⟨_,Or.inl hh,hb⟩
    exact ⟨_,Or.inr hh,hb⟩
  rw [←stack (append.mpr ⟨hE,hF⟩) hj,he,stack hE hj,stack hF hj]
  omega

end
end LangtonsAnt.BlackCountBound.Sluice.RankUnion
