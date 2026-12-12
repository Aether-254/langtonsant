import GapTriangleReplay
import TwelveAsymWindow
import TiltTests

namespace LangtonsAnt.Oblique
namespace Gap
open Twelve.Energy.Certified Tilt DiagonalStrip EastExcursionReplay

/-!
# A shorter floor for the asymmetric detector

Set F = X+17. Up to first arrival at F, it is enough to know the raw
floor through F−6. At its first possible violation the ant must arrive
vertically, on white, and turn west through the floor. The four potential
violations nearest F are ruled out by GapTriangleReplay.
-/

variable {s : State} {X Y : Int} {N : Nat}

theorem first_edge (hx : s.pos.1 < X-5) (he : X+17 ≤ (run s N).pos.1) :
    ∃ M, M ≤ N ∧ (run s M).pos.1 = X+17 ∧ (run s M).dir = .east ∧
      ∀ t, t < M → (run s t).pos.1 < X+17 := by
  obtain ⟨j,hjN,hj,hmin⟩ := least_witness
    (fun i => X+17 ≤ (run s i).pos.1) N he
  cases j with
  | zero => rw [run_zero] at hj; omega
  | succ j =>
    have ht := eastEntry_positions (cut:=X+16) (s:=s) (t:=j)
      ⟨by have := hmin j (by omega); omega,by omega⟩
    exact ⟨j+1,hjN,by omega,ht.2.2,fun i hi => Int.lt_of_not_ge (hmin i hi)⟩

theorem floor (h0 : s.pos.1 < X-5)
    (hw : ∀ p : Point, X-5 ≤ p.1 → s.board p = false)
    (ha : Y%2 = axisParity s)
    (hf : ∀ i, i ≤ N → X-6 ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+11 →
      Y ≤ weight (run s i).pos)
    (he : (run s N).dir = .east)
    (hm : ∀ t, t < N → (run s t).pos.1 < X+17)
    (t : Nat) (ht : t ≤ N) (hx : X-5 ≤ (run s t).pos.1) :
    Y+1 ≤ weight (run s t).pos := by
  by_cases h : weight (run s t).pos ≤ Y
  · obtain ⟨i,hi,⟨hix,hiy⟩,hmin⟩ := least_witness
      (fun j => X-5 ≤ (run s j).pos.1 ∧ weight (run s j).pos ≤ Y) t ⟨hx,h⟩
    have white : (run s i).board (run s i).pos = false := by
      have hn (j : Nat) (hj : j < i) : (run s j).pos ≠ (run s i).pos := by
        intro heq
        exact hmin j hj (by rw [heq]; exact ⟨hix,hiy⟩)
      rw [untouched hn]
      exact hw _ hix
    have prev (j : Nat) (hj : j < i) (hp : X-5 ≤ (run s j).pos.1) :
        Y+1 ≤ weight (run s j).pos := by
      have := hmin j hj
      omega
    cases i with
    | zero => rw [run_zero] at hix; omega
    | succ i =>
      have mv : move (run s i).pos (run s (i+1)).dir = (run s (i+1)).pos := rfl
      have hdir : (run s (i+1)).dir = .south ∧ weight (run s (i+1)).pos = Y := by
        have hb : X-6 ≤ (run s i).pos.1 := by
          rw [←mv] at hix
          cases hd : (run s (i+1)).dir <;> rw [hd] at hix <;> simp only [move] at hix <;> omega
        by_cases hp : X-5 ≤ (run s i).pos.1
        · have hv := prev i (by omega) hp
          rw [←mv] at hiy ⊢
          cases hd : (run s (i+1)).dir <;> rw [hd] at hiy <;>
            simp [weight,move] at hiy hv ⊢ <;> try omega
          have heq : weight (run s (i+1)).pos = Y := by
            rw [←mv,hd]
            simp [move,weight]
            omega
          have hh := edge_axis (o:=false) ha (.inl heq)
          rw [hd] at hh
          contradiction
        · have hv := hf i (by omega) hb (by omega)
          rw [←mv] at hiy hix
          cases hd : (run s (i+1)).dir <;> rw [hd] at hiy hix <;>
            simp [weight,move] at hiy hv hix <;> omega
      have hlt : i+1 < N := by
        by_cases heq : i+1=N
        · rw [←heq] at he
          have := hdir.1
          rw [he] at this
          contradiction
        · omega
      have hu := hm (i+1) hlt
      have hs : (run s (i+1+1)).pos = move (run s (i+1)).pos .west := by
        change move _ (turn ((run s (i+1)).board (run s (i+1)).pos)
          (run s (i+1)).dir) = _
        rw [white,hdir.1]
        rfl
      by_cases hc : (run s (i+1)).pos.1 ≤ X+12
      · have hh := hf (i+1+1) (by omega) (by rw [hs]; simp only [move]; omega)
          (by rw [hs]; simp only [move]; omega)
        rw [hs] at hh
        simp [weight,move] at hh hiy
        omega
      · exact (Corner.obstruct (A := X+12) (by omega : s.pos.1 < X+12)
          (fun p hp => hw p (by omega)) ha
          (fun j hj => by have := hm j (by omega); omega)
          (fun j hj hp => prev j hj (by omega)) (by omega) hdir.2).elim
  · omega

theorem finite (h0 : s.pos.1 < X-5)
    (hw : ∀ p : Point, X-5 ≤ p.1 → s.board p = false)
    (ha : Y%2 = axisParity s)
    (hf : ∀ i, i ≤ N → X-6 ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+11 →
      Y ≤ weight (run s i).pos)
    (hr : ∀ i, i ≤ N → X ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+17 →
      weight (run s i).pos ≤ Y+14) (he : X+17 ≤ (run s N).pos.1) :
    ∃ j, j ≤ N ∧ Subband.Embedded 13 (Y+1) (run s j) := by
  obtain ⟨M,hM,hx,hd,hm⟩ := first_edge h0 he
  obtain ⟨j,hj,hseed⟩ := asymmetric_thirteen (X := X) (B := Y+1) (N := M)
    (by omega : s.pos.1 < X-4) (fun p hp => hw p (by omega)) (by omega)
    (fun i hi hx _ => floor h0 hw ha (fun t ht => hf t (by omega)) hd hm i hi hx)
    (fun i hi hx hx' => by have := hr i (by omega) hx hx'; omega) (by omega)
  exact ⟨j,by omega,hseed⟩

theorem detector (h0 : s.pos.1 < X-5)
    (hw : ∀ p : Point, X-5 ≤ p.1 → s.board p = false)
    (ha : Y%2 = axisParity s)
    (hf : ∀ i, X-6 ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+11 →
      Y ≤ weight (run s i).pos)
    (hr : ∀ i, X ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+17 →
      weight (run s i).pos ≤ Y+14) (he : EscapesEast s) :
    EventuallyStandard s := by
  obtain ⟨N,hN⟩ := he (X+17)
  obtain ⟨j,_,hj⟩ := finite h0 hw ha (fun i _ => hf i) (fun i _ => hr i)
    (Int.le_of_lt (hN N (Nat.le_refl N)))
  obtain ⟨t,ht⟩ := Subband.embedded_standard hj
  exact ⟨j+t,_,⟨.inl rfl,.inr rfl⟩,WidthTen.standard_of_suffix ht⟩

end Gap
end LangtonsAnt.Oblique
