import BasinGapTraffic

/-!
# A thin ray forbids the relevant reversal

With one vertical predecessor per column, an east-to-west reversal
implies a later entry over the same predecessor, hence a sparse
column. With one horizontal destination per column, a west-to-east
reversal implies a previous east departure through the same site.
In both cases a sparse column cannot make the reversal.
-/
namespace LangtonsAnt.Basin.Gap
open Spray Ford

variable {s : State} {A X : Int} {i : Nat}

theorem both (hd : axis s i=true) :
    axis s (i+2)=true ∧ (run s (i+1)).pos.1=(run s i).pos.1 := by
  exact ⟨by rw [alternate,alternate,hd];rfl,(vertical _ hd).1⟩

theorem Thin.east (h : Thin s A false) (hu : Unbounded s)
    (hw : s.pos.1<A) (hx : A<(run s i).pos.1) (hi : (run s i).dir=.east) :
    (run s (i+2)).dir=.east := by
  let Y := (run s i).pos.1
  have hd : axis s i=true := by unfold axis;rw [hi];rfl
  obtain ⟨ht,ht'⟩ := both hd
  by_cases he : (run s (i+2)).dir=.east
  · exact he
  have hh : (run s (i+2)).pos.1<Y := by
    have hq : (run s (i+2)).pos=move (run s (i+1)).pos (run s (i+2)).dir := rfl
    unfold axis at ht
    unfold Y
    cases hw' : (run s (i+2)).dir <;>
      simp only [hw',Direction.horizontal,move] at hq ht he <;>
      first | contradiction | rw [hq];dsimp only;omega
  obtain ⟨j,hj,hj',hj''⟩ := arrival hu hh
  have hs := h.repeat_east (X:=Y) (by unfold Y;omega) hx rfl hj' hi hj'' (by omega)
  obtain ⟨n,hn⟩ := hu Y
  have hc := (hs.crosses (by unfold Y;omega) hn rfl hd).1
  exact (hc.trans hi)

theorem Thin.west (h : Thin s A true) (hu : Unbounded s)
    (hw : s.pos.1<A) (hx : A<(run s i).pos.1) (hi : (run s i).dir=.west) :
    (run s (i+2)).dir=.west := by
  let Y := (run s i).pos.1
  have hd : axis s i=true := by unfold axis;rw [hi];rfl
  obtain ⟨ht,ht'⟩ := both hd
  by_cases he : (run s (i+2)).dir=.west
  · exact he
  have ha : (run s (i+2)).dir=.east := by
    unfold axis at ht
    cases hh : (run s (i+2)).dir <;> simp only [hh,Direction.horizontal] at ht he ⊢ <;> first | contradiction | rfl
  have hb : (run s (i+2)).pos.1=Y+1 := by
    have hq : (run s (i+2)).pos=move (run s (i+1)).pos (run s (i+2)).dir := rfl
    rw [hq,ha,move]
    exact congrArg (·+1) ht'
  have hp := later (s:=s) (i:=i) (by omega)
  have hq : (run s (i-1)).pos.1=Y+1 := by
    have hh := came s hp
    rw [hi,move] at hh
    unfold Y
    rw [hh];dsimp only;omega
  obtain ⟨j,hj,hj'⟩ := Spray.crossing (show s.pos.1<Y+1 by unfold Y;omega) (Int.le_of_eq hq.symm)
  have hj'' := first_heading (by unfold Y;omega) hj'
  have hs := h.repeat_exit (X:=Y) (by unfold Y;omega) hx hj'.1 hb hj'' ha (by omega)
  obtain ⟨n,hn⟩ := hu Y
  have hc := (hs.crosses (by unfold Y;omega) hn rfl hd).1
  exact hc.trans hi

end LangtonsAnt.Basin.Gap
