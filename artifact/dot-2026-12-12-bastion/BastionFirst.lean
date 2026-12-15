import BastionStable
import MirrorGeometry

/-! The right halo is unnecessary for a first-exit contradiction.
On a virgin black rim the arrival is horizontal. The preceding and
following weights straddle that rim. The following cell is in the same
column, and a preceding cell to the east would itself be an earlier
exit. Only one extra column to the west is required. -/
namespace LangtonsAnt.Oblique.Bastion
open Tilt WidthTen Mirror DiagonalStrip EastExcursionReplay

variable {s : State} {X B : Int} {N k : Nat} {D : Row → Prop}

def Raw (s : State) (X B : Int) :=
  ∀ t, X-2 ≤ (run s t).pos.1 → (run s t).pos.1 ≤ X+6 →
    B-1 ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+11

theorem first (hw : s.pos.1 < X-2) (hf : ∀ p : Point, X-1 ≤ p.1 → s.board p = true)
    (hp : B%2 = axisParity s) (hg : Raw s X B) (hc : Clear X B s) (hx : X-1 ≤ (run s N).pos.1)
    (hh : ¬Bounded B (run s N))
    (hm : ∀ j, j < N → X-1 ≤ (run s j).pos.1 → Bounded B (run s j)) :
    Prefix s X B N := by
  refine ⟨?_,hh,hm,?_⟩
  by_cases hle : (run s N).pos.1 ≤ X+6
  · have h := hg N (by omega) hle
    have hb : (run s N).board (run s N).pos = true := by
      have hn (j : Nat) (hj : j < N) : (run s j).pos ≠ (run s N).pos := by
        intro he
        exact hh (by
          have := hm j hj (by rw [he];exact hx)
          unfold Bounded at this ⊢
          rwa [he] at this)
      rw [untouched hn]
      exact hf _ hx
    have hd : (run s N).dir.horizontal = true := by
      have ha := hp.trans (axisParity_run s N).symm
      unfold axisParity at ha
      unfold Bounded at hh
      cases he : (run s N).dir.horizontal
      · rw [he] at ha
        simp at ha;omega
      · rfl
    cases N with
    | zero => rw [run_zero] at hx;omega
    | succ n =>
      have hv : move (run s n).pos (run s (n+1)).dir = (run s (n+1)).pos := rfl
      have hz : (run s (n+1+1)).pos = move (run s (n+1)).pos
          (turn true (run s (n+1)).dir) := by
        change move _ (turn ((run s (n+1)).board (run s (n+1)).pos) (run s (n+1)).dir) = _
        rw [hb]
      have hs : (run s (n+1+1)).pos.1 = (run s (n+1)).pos.1 := by
        rw [hz]
        cases he : (run s (n+1)).dir <;> rw [he] at hd <;> first | contradiction | rfl
      have hn := hg (n+1+1) (by omega) (by omega)
      have hprev : B-1 ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+11 := by
        by_cases hu : X-1 ≤ (run s n).pos.1
        · have := hm n (by omega) hu
          unfold Bounded at this
          omega
        · have := crossing_displacement (run s n) 1
          rw [←run_add] at this
          exact hg n (by omega) (by omega)
      unfold Bounded at hh
      rw [hz] at hn
      rw [←hv] at hn hh
      cases he : (run s (n+1)).dir <;> rw [he] at hn hh hd <;>
        simp [move,weight,turn,Direction.left,Direction.horizontal] at hn hh hd hprev <;> omega
  · omega
  · intro b ht hx hh' hd hs
    refine impossible ht ?_ ?_ hx hh' hd hs
    · intro p hp ho
      have hn (j : Nat) (hj : j < N) : (run s j).pos ≠ p := by
        intro he
        have hz := hm j hj (by rw [he];omega)
        unfold Bounded at hz
        rw [he] at hz
        exact ho hz
      rw [untouched hn,hf _ (by omega)]
    · intro j
      rw [←run_add]
      exact hc _

theorem trapped (htm : Wall.Timed D k) (hsouth : Wall.Safe true 7 k D)
    (hsafe : Safe k D)
    (hr : Table D) (hw : s.pos.1 < X-2)
    (hf : ∀ p : Point, X-1 ≤ p.1 → s.board p = true)
    (hp : B%2 = axisParity s) (hg : Raw s X B) (hc : Clear X B s)
    (he : ∃ j, X+11 < (run s j).pos.1) : Stable B s := by
  by_cases hb : ∃ j, X-1 ≤ (run s j).pos.1 ∧ ¬Bounded B (run s j)
  · obtain ⟨j,hj⟩ := hb
    obtain ⟨n,_,⟨hx,hh⟩,hm⟩ := least_witness
      (fun t => X-1 ≤ (run s t).pos.1 ∧ ¬Bounded B (run s t)) j hj
    apply stable htm hsafe hr (by omega : s.pos.1 < X) (fun p h => hf p (by omega)) hp
      (first hw hf hp hg hc hx hh _)
    intro t ht hX
    exact Classical.byContradiction (fun hy => hm t ht ⟨hX,hy⟩)
  · apply Wall.south_stable htm hsouth hr (by omega : s.pos.1 < X)
      (fun p h => hf p (by omega)) hp _ he
    exact fun t hx _ => Classical.byContradiction (fun hy => hb ⟨t,hx,hy⟩)

end LangtonsAnt.Oblique.Bastion
