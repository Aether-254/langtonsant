import ShallowCertified

/-!
A thirteen-unit eastward rectangle in place of the earlier fourteen.
The terminal point needs no right halo: it is the first east arrival,
so parity removes both height endpoints there.
-/
namespace LangtonsAnt.Oblique.Flat
open Tilt WidthTen DiagonalStrip EastExcursionReplay

variable {s : State} {X Y : Int} {N : Nat}

def Rectangle (s : State) (X Y : Int) : Prop :=
  ∀ t, X-2 ≤ (run s t).pos.1 → (run s t).pos.1 ≤ X+11 →
    Y ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ Y+12

private theorem through {p q : Point} {dir : Direction}
    (hv : dir.horizontal = false) (hm : move p dir = q)
    (hl : X-1 ≤ q.1) (hu : q.1 ≤ X+10) :
    p.1 = q.1 ∧ X-2 ≤ (move q (turn false dir)).1 ∧
    (move q (turn false dir)).1 ≤ X+11 ∧
    (weight p < weight q ∧ weight q < weight (move q (turn false dir)) ∨
     weight (move q (turn false dir)) < weight q ∧ weight q < weight p) := by
  subst q
  cases dir <;> simp [weight,move,Direction.horizontal,turn,Direction.right] at * <;> omega

theorem Rectangle.corridor (hw : Rectangle s X Y) (ha : Y%2 = axisParity s)
    (h0 : s.pos.1 < X-2) (hf : ∀ p : Point, X-2 ≤ p.1 → s.board p = false)
    (hne : X+11 ≤ (run s N).pos.1) (hpre : ∀ j < N, (run s j).pos.1 < X+11) :
    Corridor s X (Y+1) N := by
  have hn : N ≠ 0 := by intro he; rw [he,run_zero] at hne; omega
  obtain ⟨i,rfl⟩ : ∃ i, N = i+1 := ⟨N-1,by omega⟩
  have hh := eastEntry_positions (cut := X+10) (s := s) (t := i)
    ⟨by have := hpre i (by omega); omega,by omega⟩
  have hN := hh.2.1
  intro t ht hx
  have hu : (run s t).pos.1 ≤ X+11 := by
    by_cases he : t=i+1
    · rw [he]; omega
    · have := hpre t (by omega); omega
  have hb := hw t (by omega) hu
  by_cases he : weight (run s t).pos = Y ∨ weight (run s t).pos = Y+12
  · obtain ⟨k,hk,hp,hfirst⟩ := least_witness
      (fun j => (run s j).pos = (run s t).pos) t rfl
    have hwhite : (run s k).board (run s k).pos = false := by
      rw [hp,untouched hfirst]
      exact hf _ (by omega)
    have hk0 : k ≠ 0 := by
      intro hz
      rw [hz,run_zero] at hp
      rw [hp] at h0
      omega
    have hv : (run s k).dir.horizontal = false := by
      have ha' : weight (run s t).pos % 2 = axisParity s := by omega
      exact edge_axis ha' (o := false) (.inl (by rw [hp];rfl))
    have hk' : k < i+1 := by
      by_cases hk'' : k = i+1
      · rw [hk'',hh.2.2] at hv
        contradiction
      · omega
    have hx' : (run s t).pos.1 ≤ X+10 := by have := hpre k hk'; rw [hp] at this; omega
    obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    have hm : move (run s j).pos (run s (j+1)).dir = (run s t).pos := hp
    obtain ⟨hx₀,hx₁,hx₂,hs⟩ := through hv hm hx hx'
    have hnext : (run s (j+1+1)).pos = move (run s t).pos (turn false (run s (j+1)).dir) := by
      change move (run s (j+1)).pos
        (turn ((run s (j+1)).board (run s (j+1)).pos) (run s (j+1)).dir) = _
      rw [hwhite,hp]
    have hl := hw j (by omega) (by omega)
    have hr := hw (j+1+1) (by rw [hnext]; exact hx₁) (by rw [hnext]; exact hx₂)
    rw [hnext] at hr
    omega
  · omega

theorem Rectangle.standard (hw : Rectangle s X Y) (ha : Y%2 = axisParity s)
    (h0 : s.pos.1 < X-2) (hf : ∀ p : Point, X-2 ≤ p.1 → s.board p = false)
    (he : Unbounded s false) : ∃ T, StandardHighwayFrom s T (2,-2) := by
  obtain ⟨n,hn⟩ := he (X+11)
  obtain ⟨N,_,hN,hmin⟩ := least_witness (fun j => X+11 ≤ (run s j).pos.1) n hn
  have hc := hw.corridor ha h0 hf hN (fun j hj => by have := hmin j hj; omega)
  apply finite_crossing_standard_of_footprint GeneratedDict.checkedRoster Certified.timedRoster
    GeneratedDict.checkedFootprint (by decide) (by omega : s.pos.1 < X) _ (by omega) hc (by omega)
  intro p hp _ _
  simp [hf p (by omega)]

#print axioms Rectangle.standard
end LangtonsAnt.Oblique.Flat
