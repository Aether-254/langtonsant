import PinnacleRoster
import WallGeometry
import TiltTests

namespace LangtonsAnt.Oblique.Pinnacle
open WidthTen Mirror Tilt DiagonalStrip EastExcursionReplay

variable {s : State} {X B : Int} {N k : Nat} {D : Row → Prop}

def Roof (s : State) (X B : Int) : Prop :=
  ∀ j, ((run s j).pos.1 = X+8 → weight (run s j).pos ≤ B+11) ∧
    ((run s j).pos.1 = X+9 → weight (run s j).pos ≤ B+12)

theorem first
    (hf : ∀ p : Point, X-1 ≤ p.1 → s.board p = false)
    (hw : Wall.Guarded X B 7 s) (hr : Roof s X B)
    (hx : X-1 ≤ (run s N).pos.1) (hb : ¬ Bounded B (run s N))
    (hm : ∀ j, j < N → X-1 ≤ (run s j).pos.1 → Bounded B (run s j)) :
    Stop s X B N := by
  refine ⟨Int.lt_of_not_ge (fun h => hb (hw N hx (by omega))),hb,hm,?_⟩
  have white (u v : Int) (hu : 7 ≤ u) (hv : 11 ≤ v) :
      (run s N).board (pt X B u v) = false := by
    have hp : X-1 ≤ (pt X B u v).1 := by simp only [pt];omega
    have hne (j : Nat) (hj : j < N) : (run s j).pos ≠ pt X B u v := by
      intro h
      have hq := hm j hj (by rw [h];exact hp)
      unfold Bounded at hq
      rw [h,pt_weight] at hq
      omega
    rw [untouched hne,hf _ hp]
  intro hp hd hburn
  rcases burn hp hd (white _ _ (by decide) (by decide)) (white _ _ (by decide) (by decide))
      (white _ _ (by decide) (by decide)) (white _ _ (by decide) (by decide)) hburn with h|h
  · rw [←run_add] at h
    have hw' := (hr (N+7)).1 (by rw [h];rfl)
    rw [h,pt_weight] at hw'
    omega
  · rw [←run_add] at h
    have hw' := (hr (N+10)).2 (by rw [h];rfl)
    rw [h,pt_weight] at hw'
    omega

theorem captured (hr : Roster D) (htm : TimedRight D k) (hs : Safe k D)
    (hpale : Wall.White)
    (h0 : s.pos.1 < X) (hf : ∀ p : Point, X-1 ≤ p.1 → s.board p = false)
    (ha : (B+1)%2 = axisParity s) (hw : Wall.Guarded X B 7 s) (hu : Roof s X B)
    (he : EscapesEast s) : ∃ T, StandardHighwayFrom s T (2,-2) := by
  by_cases hit : ∃ j, X-1 ≤ (run s j).pos.1 ∧ ¬Bounded B (run s j)
  · obtain ⟨j,hj⟩ := hit
    obtain ⟨n,_,⟨hx,hh⟩,hm⟩ := least_witness
      (fun t => X-1 ≤ (run s t).pos.1 ∧ ¬Bounded B (run s t)) j hj
    have stop : Stop s X B n := first hf hw hu hx hh (fun t ht hX =>
      Classical.byContradiction (fun hy => hm t ht ⟨hX,hy⟩))
    have hb : CellMask X B s.board 0 := by
      intro p hp _ _
      simp [hf p (by omega)]
    obtain ⟨m,hx',hd',hz⟩ := seed hr htm hs h0 hb ha stop
    obtain ⟨u,hv⟩ := canonical_seed (s:=run s m) rfl hx' hd' hz
    exact ⟨m+u,standard_of_suffix hv⟩
  · apply hpale.bound h0 (fun p hp => hf p (by omega)) ha _ he
    exact fun t hx _ => Classical.byContradiction (fun hy => hit ⟨t,hx,hy⟩)

end LangtonsAnt.Oblique.Pinnacle
