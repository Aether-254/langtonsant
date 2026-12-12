import RecordRoster
import TiltTests

/-! The record test on raw geometric bounds. For X−2 through X+8 we
need just thirteen raw levels. A first hit on either rim must move
straight through it in weight, so the only possible high violation is
the instant before reaching X+9. -/
namespace LangtonsAnt.Oblique.Record
open WidthTen Mirror Tilt DiagonalStrip EastExcursionReplay

variable {s : State} {X B : Int} {N k : Nat} {D : Row → Prop}

def Raw (s : State) (X B : Int) (N : Nat) : Prop :=
  ∀ i, i < N → X-2 ≤ (run s i).pos.1 →
    B-1 ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+11

theorem interior (h0 : s.pos.1 < X-2)
    (hf : ∀ p : Point, X-1 ≤ p.1 → s.board p = false)
    (ha : (B+1)%2 = axisParity s) (hg : Raw s X B N)
    (i : Nat) (hi : i+1 < N) (hx : X-1 ≤ (run s i).pos.1) :
    Bounded B (run s i) := by
  unfold Bounded
  have hh := hg i (by omega) (by omega)
  by_cases he : weight (run s i).pos = B-1 ∨ weight (run s i).pos = B+11
  · obtain ⟨u,hu,hp,hfirst⟩ := least_witness
      (fun j => (run s j).pos = (run s i).pos) i rfl
    have hwhite : (run s u).board (run s u).pos = false := by
      rw [hp,untouched hfirst]
      exact hf _ hx
    have hn : u ≠ 0 := by
      intro hz
      rw [hz,run_zero] at hp
      rw [hp] at h0
      omega
    obtain ⟨j,rfl⟩ : ∃ j, u=j+1 := ⟨u-1,by omega⟩
    have hd : (run s (j+1)).dir.horizontal = false :=
      edge_axis (o:=false) (B:=weight (run s i).pos) (by omega) (.inl (by rw [hp];rfl))
    have hm : move (run s j).pos (run s (j+1)).dir = (run s i).pos := hp
    have hs : (run s (j+1+1)).pos =
        move (run s i).pos (turn false (run s (j+1)).dir) := by
      change move _ (turn ((run s (j+1)).board (run s (j+1)).pos) (run s (j+1)).dir) = _
      rw [hwhite,hp]
    have hprev := hg j (by omega) (by
      rw [←hm] at hx
      cases dh : (run s (j+1)).dir <;> rw [dh] at hx <;> simp only [move] at hx <;> omega)
    have hnext := hg (j+1+1) (by omega) (by
      rw [hs]
      cases turn false (run s (j+1)).dir <;> simp only [move] <;> omega)
    rw [hs] at hnext
    rw [←hm] at he hnext
    cases d : (run s (j+1)).dir <;> rw [d] at hd he hnext <;>
      simp [weight,move,turn,Direction.horizontal,Direction.right] at hd he hprev hnext <;> omega
  · omega

theorem stop (h0 : s.pos.1 < X-2) (hf : ∀ p : Point, X-1 ≤ p.1 → s.board p = false)
    (ha : (B+1)%2 = axisParity s) (hg : Raw s X B N)
    (hx : (run s N).pos.1 = X+9) (hd : (run s N).dir = .east)
    (hy : weight (run s N).pos = B+12)
    (hm : ∀ i, i < N → (run s i).pos.1 < X+9) :
    Stop s X B (N-1) := by
  cases N with
  | zero => rw [run_zero] at hx; omega
  | succ t =>
    have hv : (run s (t+1)).pos = move (run s t).pos .east := by rw [←hd];rfl
    rw [hv] at hx hy
    have he : weight (run s t).pos = B+11 := by simp [move,weight] at hy ⊢;omega
    change Stop s X B t
    refine ⟨hf _ (by simp only [mark];omega),fun i hi => by have := hm i (by omega); omega,
      fun i hi => interior h0 hf ha hg i (by omega), by simp [move] at hx;omega,he,?_⟩
    exact edge_axis (o:=false) (B:=B+11) (by omega) (.inl he)

theorem captured (hr : Roster D) (htm : TimedRight D k) (hs : Safe k D)
    (h0 : s.pos.1 < X-2) (hf : ∀ p : Point, X-1 ≤ p.1 → s.board p = false)
    (ha : (B+1)%2 = axisParity s) (hg : Raw s X B N)
    (hx : (run s N).pos.1 = X+9) (hd : (run s N).dir = .east)
    (hy : weight (run s N).pos = B+12)
    (hm : ∀ i, i < N → (run s i).pos.1 < X+9) :
    ∃ T, StandardHighwayFrom s T (2,-2) := by
  have hb : CellMask X B s.board 0 := by
    intro p hp _ _
    simp [hf p (by omega)]
  obtain ⟨n,hx',hd',hz⟩ := seed hr htm hs (by omega) hb ha (stop h0 hf ha hg hx hd hy hm)
  obtain ⟨u,hu⟩ := canonical_seed (s:=run s n) rfl hx' hd' hz
  exact ⟨n+u,standard_of_suffix hu⟩

end LangtonsAnt.Oblique.Record
