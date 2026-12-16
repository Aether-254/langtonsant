import RibbonSpin

/-!
# Square frames on late standard orbits by padding only inactive sides
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

open Paint Paint.Raw

variable {s : State} {a b c d : Int} {U t : Nat}

private theorem inactive (h : HighwayFrom s U 104 (-2,-2)) (ht : U+104≤t)
    (q : Direction) (hq : q=.east ∨ q=.north) :
    along q (run s (t+1)).pos ≤ front s a b c d q t := by
  have hm := front_mono s a b c d q (show t-103≤t by omega)
  have hv := front_head s a b c d q (t-103)
  have he := (h (t-103) (by omega)).1
  rw [show t-103+104=t+1 by omega] at he
  rw [he]
  rcases hq with rfl|rfl <;> simp only [along] at hv ⊢ <;> omega

private theorem active (h : HighwayFrom s U 104 (-2,-2)) (ht : U+104≤t) :
    record s a b c d t=true ↔
      front s a 0 c 0 .west t < along .west (run s (t+1)).pos ∨
      front s a 0 c 0 .south t < along .south (run s (t+1)).pos := by
  rw [mark]
  constructor
  · rintro ⟨q,hq⟩
    cases q with
    | west => exact .inl hq
    | south => exact .inr hq
    | east => exact False.elim (Int.not_lt.mpr (inactive h ht .east (.inl rfl)) hq)
    | north => exact False.elim (Int.not_lt.mpr (inactive h ht .north (.inr rfl)) hq)
  rintro (hw|hs)
  · exact ⟨.west,hw⟩
  exact ⟨.south,hs⟩

/-- Changing the initial positive edges has no effect on *any* record
from one full period into a southwest standard translation. -/
theorem pad_inactive (h : HighwayFrom s U 104 (-2,-2)) (ht : U+104≤t)
    (a b c d b' d' : Int) : record s a b c d t=record s a b' c d' t := by
  rw [Bool.eq_iff_iff,active h ht,active h ht]

private theorem pad_edge (x : Nat → Int) {m : Int}
    (ht : edge x 0 t≤m) : edge x m t=m := by
  induction t with
  | zero =>
    rw [edge] at ht ⊢
    omega
  | succ t ih =>
    rw [edge] at ht ⊢
    have := ih (by omega)
    omega

/-- At any specified time one can pad only the east and north edges of
a zero envelope to give equal final historical spans. -/
theorem pad_square (s : State) (t : Nat) :
    ∃ b d : Int, 0≤b ∧ 0≤d ∧ (survey s 0 b 0 d t).square := by
  let e := front s 0 0 0 0 .east t
  let w := front s 0 0 0 0 .west t
  let n := front s 0 0 0 0 .north t
  let z := front s 0 0 0 0 .south t
  let r := max (e+w) (n+z)
  have he : 0≤e := edge_initial _ _ _
  have hn : 0≤n := edge_initial _ _ _
  have hx : e≤r-w := by unfold r;omega
  have hy : n≤r-z := by unfold r;omega
  refine ⟨r-w,r-z,by omega,by omega,?_⟩
  have xe : front s 0 (r-w) 0 (r-z) .east t=r-w :=
    pad_edge (fun i => along .east (run s i).pos) hx
  have yn : front s 0 (r-w) 0 (r-z) .north t=r-z :=
    pad_edge (fun i => along .north (run s i).pos) hy
  have xw : front s 0 (r-w) 0 (r-z) .west t=w := rfl
  have ys : front s 0 (r-w) 0 (r-z) .south t=z := rfl
  unfold Survey.square survey
  rw [xe,yn,xw,ys]
  omega

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.pad_inactive
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.pad_square
