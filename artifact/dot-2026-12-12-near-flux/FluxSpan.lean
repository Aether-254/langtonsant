import FluxWindow

/-!
# A uniform two-sided range from paid queried rows
-/

namespace LangtonsAnt.NearAxis.Flux

variable {a b L U R z : Int} {s : State} {n : Nat}

def Crosses (a b L U R : Int) : Prop :=
  ∀ {s : State} {n : Nat} {z : Int}, z<s.pos.2 → (run s n).pos.2<z-R →
    ∃ i, i<n ∧ z-R<(run s i).pos.2 ∧ (run s i).pos.2≤z ∧
      Paid a b L U s (run s i).pos

private theorem crosses_of {H D : Int} (h : Window H D) (ha : 0<a)
    (hw : U-L<cost a b.natAbs H D) (hr : D+pitch a b.natAbs-1≤R) :
    Crosses a b L U R := by
  intro s n z hs he
  obtain ⟨i,hi,hl,hu,hp⟩ := south_crossing h ha hw hs (n:=n) (by omega)
  exact ⟨i,hi,by omega,hu,hp⟩

def reach (a b : Int) := 19+pitch a b.natAbs

theorem positive (ha : 0<a) (b : Int) : 0<reach a b := by
  have := pitch_pos ha b.natAbs
  unfold reach
  omega

theorem crosses (ha : 0<a) (hw : U-L<bound a b) :
    Crosses a b L U (reach a b) := by
  simp only [bound] at hw
  by_cases h : U-L<cost a b.natAbs 10 20
  · exact crosses_of ten ha h (by unfold reach;omega)
  by_cases h' : U-L<cost a b.natAbs 9 11
  · exact crosses_of nine ha h' (by unfold reach;omega)
  exact crosses_of eight ha (by omega) (by unfold reach;omega)

private theorem one_side (h : Crosses a b L U R) (hr : 0<R) (hs : z<s.pos.2)
    (q : List Int)
    (hc : ∀ i, i<n → (run s i).pos.2≤z → Paid a b L U s (run s i).pos →
      (run s i).pos.2∈q) :
    z-R*((q.length:Int)+1)≤(run s n).pos.2 := by
  suffices ∀ m : Nat, q.length=m → z-R*((m:Int)+1)≤(run s n).pos.2 from this _ rfl
  intro m
  induction m generalizing z q with
  | zero =>
    intro hm
    by_cases he : (run s n).pos.2<z-R
    · obtain ⟨i,hi,_,hu,hp⟩ := h hs he
      have := hc i hi hu hp
      rw [List.length_eq_zero_iff.mp hm] at this
      contradiction
    simp only [Int.natCast_zero,Int.zero_add,Int.mul_one]
    omega
  | succ m ih =>
    intro hm
    by_cases he : (run s n).pos.2<z-R
    · obtain ⟨i,hi,hl,hu,hp⟩ := h hs he
      have hi' := hc i hi hu hp
      have hm' : (q.erase (run s i).pos.2).length=m := by
        rw [List.length_erase_of_mem hi']; omega
      have := ih (z:=z-R) (by omega) (q.erase (run s i).pos.2) (by
        intro j hj hjz hjp
        apply (List.mem_erase_of_ne (by omega : (run s j).pos.2≠(run s i).pos.2)).mpr
        exact hc j hj (by omega) hjp) hm'
      rw [Int.natCast_succ,Int.mul_add R _ 1,Int.mul_one]
      omega
    have := Int.mul_nonneg (show 0≤R by omega) (show 0≤((m+1:Nat):Int) by omega)
    rw [Int.mul_add,Int.mul_one]
    omega

/-- Every prefix endpoint (also the first as yet unqueried site) is
covered. A row list need only cover paid *queries* before n. -/
theorem two_sides (ha : 0<a) (hw : U-L<bound a b)
    (q : List Int) (hc : ∀ i, i<n → Paid a b L U s (run s i).pos → (run s i).pos.2∈q) :
    ∃ Y, ∀ i, i≤n → Y≤(run s i).pos.2 ∧
      (run s i).pos.2<Y+reach a b*((q.length:Int)+2)+3 := by
  let down := q.filter fun y => decide (y≤s.pos.2-1)
  let up := (q.map Neg.neg).filter fun y => decide (y≤ -s.pos.2-1)
  have hsize : up.length+down.length≤q.length := by
    have hh := StripFive.Support.count_split s.pos.2 q
    unfold up down
    have hm : (q.map Neg.neg).filter (fun y => decide (y≤ -s.pos.2-1)) =
        (q.filter (fun y => decide (s.pos.2+1≤y))).map Neg.neg := by
      rw [List.filter_map]
      congr 1
      apply List.filter_congr
      intro i _
      simp only [Function.comp_apply,decide_eq_decide]
      omega
    have hn : (q.map Neg.neg).filter (fun y => decide (1-s.pos.2≤y)) =
        (q.filter (fun y => decide (y≤s.pos.2-1))).map Neg.neg := by
      rw [List.filter_map]
      congr 1
      apply List.filter_congr
      intro i _
      simp only [Function.comp_apply,decide_eq_decide]
      omega
    unfold StripFive.Support.count at hh
    rw [hn,List.length_map] at hh
    rw [hm,List.length_map]
    exact hh
  have hr := positive ha b
  refine ⟨s.pos.2-1-reach a b*((down.length:Int)+1),?_⟩
  intro i hi
  have hd := one_side (crosses ha hw) hr (s:=s) (z:=s.pos.2-1) (n:=i)
    (by omega) down (by
      intro j hj hjz hjp
      exact List.mem_filter.mpr ⟨hc j (by omega) hjp,decide_eq_true hjz⟩)
  have hu := one_side (crosses (b:=b) (L:=-U) (U:=-L) ha (by omega)) hr
    (s:=rotateState .south s) (z:=-s.pos.2-1) (n:=i)
    (by change -s.pos.2-1< -s.pos.2;omega) up (by
      intro j hj hjz hjp
      rw [rotate_run] at hjz hjp ⊢
      simp only [rotateState,rotatePoint,inverseRotation,Paid,level,Int.mul_neg,Int.neg_neg]
        at hjz hjp ⊢
      apply List.mem_filter.mpr
      refine ⟨List.mem_map.mpr ⟨_,hc j (by omega) ?_,rfl⟩,decide_eq_true hjz⟩
      unfold Paid level
      rcases hjp with h|h|h
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr h))
  rw [rotate_run] at hu
  change -s.pos.2-1-reach a b*((up.length:Int)+1)≤ -(run s i).pos.2 at hu
  have hm := Int.mul_le_mul_of_nonneg_left
    (show ((up.length:Int)+1)+((down.length:Int)+1)≤(q.length:Int)+2 by omega)
    (show 0≤reach a b by omega)
  rw [Int.mul_add] at hm
  exact ⟨hd,by omega⟩

end LangtonsAnt.NearAxis.Flux
