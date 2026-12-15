import StrideBudget

/-!
# Strided coverage for arbitrary starting states

Translate and rotate the trajectory and list together. Reflection
with color reversal, used only for the universal upper bound, keeps
the sample times intact.
-/

namespace LangtonsAnt.RangePower.Root.Stride

variable {s : State} {A : List Point} {k : Nat}

theorem Covers.crop (h : Covers A s k) {m : Nat} (hm : m≤k) :
    Covers A s m := fun i hi => h i (Nat.lt_of_lt_of_le hi hm)

theorem Covers.shift (h : Covers A s k) :
    Covers (A.map (Adaptive.relocate s)) (normalize s.dir s.pos s) k := by
  intro i hi
  rw [normalize_run]
  exact (Adaptive.relocate_mem _ _ _).mpr (h i hi)

theorem Covers.mirror (h : Covers A s k) :
    Covers (A.map reflect) (RangePower.mirror s) k := by
  intro i hi
  rw [RangePower.mirror,StripRow.view_run]
  refine List.mem_map.mpr ⟨_,h i hi,?_⟩
  simp [StripRow.view,StripRow.point,StripRow.signed,reflect]

theorem Covers.white (h : Covers A s k) (hs : Canonical s) :
    ∃ B t, B.length=A.length ∧ Profile.white.Good t ∧ Covers B t k := by
  cases hb : s.board O
  · exact ⟨_,_,rfl,Profile.good_white hs hb,h⟩
  · have hc : Canonical (RangePower.mirror s) := by
      simp [Canonical,RangePower.mirror,StripRow.view,StripRow.dir,
        StripRow.point,StripRow.signed,hs.1,hs.2,O]
    have hw : (RangePower.mirror s).board O=false := by
      change (!s.board O)=false
      rw [hb];rfl
    exact ⟨_,_,List.length_map _,Profile.good_white hc hw,h.mirror⟩

theorem upper (hc : scan 56 [] Profile.white=true) (ha : A.length≤3)
    (hn : 0<A.length) (h : Covers A s k) : k<5*A.length := by
  apply Nat.lt_of_not_ge
  intro hk
  let m := 5*A.length-1
  obtain ⟨B,t,hl,hg,hb⟩ := (h.crop (m:=m+1) (by unfold m;omega)).shift.white
    (normalized _ _ rfl)
  rw [List.length_map] at hl
  have hu := origin hc hg (by omega) hb (by unfold m;omega)
  unfold m at *
  omega

theorem limit (hc : scan 56 [] Profile.white=true) {m : Nat}
    (hm : 0<m) (hu : m≤3) (ha : A.length≤m) (h : Covers A s k) :
    k<5*m := by
  by_cases he : 0<k
  · have ht := upper hc (Nat.le_trans ha hu) (List.length_pos_of_mem (h 0 he)) h
    omega
  · omega

end LangtonsAnt.RangePower.Root.Stride
