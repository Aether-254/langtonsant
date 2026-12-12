import ObliqueTube

/-!
# A geometric criterion for all non-axial translating tails

For finite initial support, bounded northeast comparability is
equivalent to a translation with opposite nonzero coordinate signs.
Rotating by a quarter turn gives the complementary sign case. The
converse does not require that the read sequence be given as periodic.
-/

namespace LangtonsAnt.Oblique

variable {s : State} {t P a b : Nat} {m n : Int}

/-- Any prescribed positive integral normal annihilating the translation
is bounded on this tail. -/
theorem tube_of_translation (hp : 0 < P) (hh : HighwayFrom s t P (m,n))
    (hz : linear a b (m,n) = 0) : ∃ B W, Tube s t a b B W := by
  let ys := (List.range P).map (fun i => linear a b (run s (t+i)).pos)
  have hm (i : Nat) (hi : i < P) : linear a b (run s (t+i)).pos ∈ ys :=
    List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  have hn : ys ≠ [] := fun he => by have h := hm 0 hp; rw [he] at h; contradiction
  let l := ys.min hn
  let u := ys.max hn
  refine ⟨l,(u-l).toNat,?_⟩
  intro j hj
  obtain ⟨i,rfl⟩ := Nat.le.dest hj
  have hh' : HighwayFrom s (t+i%P) P (m,n) := fun z hz => hh z (by omega)
  have he := linear_blocks hh' a b (i/P)
  rw [hz, Int.mul_zero, Int.add_zero, Nat.add_assoc, Nat.mod_add_div] at he
  rw [he]
  have hl : l ≤ linear a b (run s (t+i%P)).pos :=
    List.min_le_of_mem (hm _ (Nat.mod_lt _ hp))
  have hu : linear a b (run s (t+i%P)).pos ≤ u :=
    List.le_max_of_mem (hm _ (Nat.mod_lt _ hp))
  omega

theorem Opposite.normal (h : Opposite m n) : linear n.natAbs m.natAbs (m,n) = 0 := by
  change (n.natAbs : Int) * m + (m.natAbs : Int) * n = 0
  rcases h with ⟨hm,hn⟩ | ⟨hm,hn⟩
  · rw [Int.ofNat_natAbs_of_nonpos (by omega : n ≤ 0), Int.natAbs_of_nonneg (by omega : 0 ≤ m),
      Int.neg_mul, Int.mul_comm m]
    omega
  · rw [Int.ofNat_natAbs_of_nonpos (by omega : m ≤ 0), Int.natAbs_of_nonneg (by omega : 0 ≤ n),
      Int.neg_mul, Int.mul_comm m]
    omega

def Narrow (s : State) := ∃ T W : Nat, Cone (run s T) 0 W

def DescendingTail (s : State) :=
  ∃ t P : Nat, ∃ m n : Int, 0 < P ∧ Opposite m n ∧ HighwayFrom s t P (m,n)

def NonAxialTail (s : State) :=
  ∃ t P : Nat, ∃ m n : Int, 0 < P ∧ m ≠ 0 ∧ n ≠ 0 ∧ HighwayFrom s t P (m,n)

theorem narrow_of_descending (h : DescendingTail s) : Narrow s := by
  obtain ⟨t,P,m,n,hp,hs,hh⟩ := h
  obtain ⟨B,W,ht⟩ := tube_of_translation hp hh hs.normal
  have ha : 1 ≤ n.natAbs := by unfold Opposite at hs; omega
  have hb : 1 ≤ m.natAbs := by unfold Opposite at hs; omega
  exact ⟨t,W/1,ht.cone (by decide : 0 < 1) (by simpa) hb⟩

theorem narrow_iff (hf : FiniteSupport s.board) : Narrow s ↔ DescendingTail s := by
  refine ⟨?_,narrow_of_descending⟩
  rintro ⟨T,W,h⟩
  obtain ⟨t,P,m,n,hp,hs,_,_,hh,_⟩ := effective_tail h hf
  exact ⟨t,P,m,n,hp,hs,hh⟩

theorem narrow_iff_rational (hf : FiniteSupport s.board) :
    Narrow s ↔ ∃ T a b : Nat, ∃ B : Int, ∃ W : Nat, 0 < a ∧ 0 < b ∧ Tube s T a b B W := by
  constructor
  · intro h
    obtain ⟨t,P,m,n,hp,hs,hh⟩ := (narrow_iff hf).mp h
    obtain ⟨B,W,ht⟩ := tube_of_translation hp hh hs.normal
    unfold Opposite at hs
    exact ⟨t,n.natAbs,m.natAbs,B,W,by omega,by omega,ht⟩
  · rintro ⟨T,a,b,B,W,ha,hb,h⟩
    exact ⟨T,W/1,h.cone (by decide : 0 < 1) (by simpa) hb⟩

theorem nonaxial_iff (hf : FiniteSupport s.board) :
    NonAxialTail s ↔ Narrow s ∨ Narrow (rotateState .east s) := by
  rw [narrow_iff hf, narrow_iff (finiteSupport_rotate hf .east)]
  constructor
  · rintro ⟨t,P,m,n,hp,hm,hn,hh⟩
    by_cases hs : Opposite m n
    · exact .inl ⟨t,P,m,n,hp,hs,hh⟩
    · unfold Opposite at hs
      exact .inr ⟨t,P,n,-m,hp,by unfold Opposite; omega,hh.rotate .east⟩
  · rintro (⟨t,P,m,n,hp,hs,hh⟩ | ⟨t,P,m,n,hp,hs,hh⟩)
    · unfold Opposite at hs
      exact ⟨t,P,m,n,hp,by omega,by omega,hh⟩
    · have he := hh.rotate (inverseRotation .east)
      rw [rotateState_inverse] at he
      unfold Opposite at hs
      exact ⟨t,P,-n,m,hp,by omega,by omega,he⟩

end LangtonsAnt.Oblique
