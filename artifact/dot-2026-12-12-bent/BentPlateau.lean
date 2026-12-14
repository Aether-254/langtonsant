import BentDensity

/-!
# Long plateaus in a slowly changing integer corridor
-/

namespace LangtonsAnt.Bent

/-- A change in the left edge may be of arbitrary size and sign, but
forces the new value to persist for 21 rows. -/
def Stable (F : Int → Int) : Prop :=
  ∀ k, F (k-1)≠F k → ∀ y, k≤y → y≤k+20 → F y=F k

theorem plateau {F : Int → Int} (hs : Stable F) (z : Int) :
    ∃ Y, z≤Y ∧ Y≤z+20 ∧ ∀ y, Y≤y → y≤Y+20 → F y=F Y := by
  by_cases h : ∃ k, z<k ∧ k≤z+20 ∧ F (k-1)≠F k
  · obtain ⟨k,hl,hu,hk⟩ := h
    exact ⟨k,by omega,hu,hs k hk⟩
  refine ⟨z,by omega,by omega,?_⟩
  have hh : ∀ j : Nat, j≤20 → F (z+j)=F z := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have he : F (z+j)=F (z+(j+1:Nat)) := by
        apply Classical.byContradiction
        intro hn
        exact h ⟨z+(j+1:Nat),by omega,by omega,by
          rw [show z+((j+1:Nat):Int)-1=z+j by omega]
          exact hn⟩
      exact he.symm.trans (ih (by omega))
  intro y hl hu
  have := hh (y-z).toNat (by omega)
  rwa [show z+((y-z).toNat:Int)=y by omega] at this

theorem admissible_of_stable {F : Int → Int} {S : Point → Prop} (hs : Stable F)
    (h : ∀ p, S p → F p.2≤p.1 ∧ p.1<F p.2+10) : Admissible 41 10 S := by
  refine ⟨.north,?_,?_⟩
  · change Windows 41 S
    intro z
    obtain ⟨Y,hl,hu,hh⟩ := plateau hs z
    refine ⟨Y,F Y,hl,by omega,?_⟩
    intro p hy hy' hp
    have := h p hp
    rwa [hh p.2 hy (by omega)] at this
  · change Seats 10 S
    exact seats_of_interval (F:=F) h

def edge (a b U y : Int) := (U-b*y)/a-9

private theorem floor_interval {a x : Int} (ha : 0<a) :
    x/a*a≤x ∧ x<(x/a+1)*a :=
  ⟨(Int.le_ediv_iff_mul_le ha).mp (Int.le_refl _),
   (Int.ediv_lt_iff_lt_mul ha).mp (by omega)⟩

theorem edge_stable {a b : Int} (ha : 0<a) (hs : 21*(b.natAbs:Int)≤a) (U : Int) :
    Stable (edge a b U) := by
  intro k hk y hl hu
  unfold edge at hk ⊢
  let t := (U-b*k)/a
  have h₀ : t*a≤U-b*k ∧ U-b*k<(t+1)*a := floor_interval ha
  have he : U-b*(k-1)<t*a ∨ (t+1)*a≤U-b*(k-1) := by
    by_cases h : U-b*(k-1)<t*a
    · exact Or.inl h
    right
    apply Int.le_of_not_gt
    intro ht
    have hx := (Int.le_ediv_iff_mul_le ha).mpr (Int.le_of_not_gt h)
    have hy := (Int.ediv_lt_iff_lt_mul ha).mpr ht
    unfold t at hx hy
    omega
  rw [Int.mul_sub,Int.mul_one,Int.add_mul,Int.one_mul] at he
  rw [Int.add_mul,Int.one_mul] at h₀
  have hz : t*a≤U-b*y ∧ U-b*y<(t+1)*a := by
    rw [Int.add_mul,Int.one_mul]
    by_cases hb : 0≤b
    · have := Int.mul_le_mul_of_nonneg_left hl hb
      have h := Int.mul_le_mul_of_nonneg_left hu hb
      rw [Int.mul_add,Int.mul_comm b 20] at h
      omega
    · have h := Int.mul_le_mul_of_nonneg_left hl (show 0≤ -b by omega)
      have h' := Int.mul_le_mul_of_nonneg_left hu (show 0≤ -b by omega)
      rw [Int.neg_mul,Int.neg_mul] at h h'
      rw [Int.mul_add,Int.mul_comm b 20] at h'
      omega
  have hx := (Int.le_ediv_iff_mul_le ha).mpr hz.1
  have hy := (Int.ediv_lt_iff_lt_mul ha).mpr hz.2
  unfold t at hx hy
  omega

end LangtonsAnt.Bent
