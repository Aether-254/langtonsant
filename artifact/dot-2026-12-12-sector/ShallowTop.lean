import TiltTests

/-!
# Width-eleven detector with an aligned outer level

For an eastward first passage [S,S+14], an upper level of vertical
arrival parity cannot appear even at S. The previous position is in the
same column; the next, if the first visit reads white, would leave the
strip one column farther east. No extra west lookback is needed here.
-/
namespace LangtonsAnt.Oblique.Tilt
open EastExcursionReplay

variable {s : State} {B S : Int} {j : Nat}

theorem top_trim (h0 : s.pos.1 < S) (hw : ∀ p : Point, S ≤ p.1 → s.board p = false)
    (ha : B%2 = axisParity s)
    (hs : ∀ t, S ≤ (run s t).pos.1 → (run s t).pos.1 ≤ S+14 → weight (run s t).pos ≤ B)
    (hp : ∀ i, i < j → (run s i).pos.1 < S+14)
    (hl : S ≤ (run s j).pos.1) (hu : (run s j).pos.1 ≤ S+14) :
    weight (run s j).pos < B := by
  have hb := hs j hl hu
  by_cases he : weight (run s j).pos = B
  · obtain ⟨k,hk,hpos,hfirst⟩ := least_witness
      (fun i => (run s i).pos = (run s j).pos) j rfl
    have hwhite : (run s k).board (run s k).pos = false := by
      rw [hpos, untouched hfirst]
      exact hw _ hl
    have hk0 : k ≠ 0 := by
      intro hz
      rw [hz,run_zero] at hpos
      rw [hpos] at h0
      omega
    obtain ⟨i,rfl⟩ : ∃ i, k=i+1 := ⟨k-1,by omega⟩
    have hv : (run s (i+1)).dir.horizontal = false :=
      edge_axis ha (o := false) (.inl (by rw [hpos]; exact he))
    have hm : move (run s i).pos (run s (i+1)).dir = (run s j).pos := hpos
    have hx : (run s i).pos.1 = (run s j).pos.1 := by
      rw [← hm]
      cases hd : (run s (i+1)).dir <;> rw [hd] at hv <;> simp only [move,Direction.horizontal] at hv ⊢ <;> contradiction
    have hi := hp i (by omega)
    have hy := hs i (by omega) (by omega)
    have hd : (run s (i+1)).dir = .north := by
      rw [← hm,WhiteBarrier.move_y] at he
      cases hd : (run s (i+1)).dir <;>
        rw [hd] at he hv <;> simp only [WhiteBarrier.dy,Direction.horizontal] at he hv ⊢ <;> first | contradiction | omega
    have hn : (run s (i+1+1)).pos = move (run s j).pos .east := by
      change move (run s (i+1)).pos
        (turn ((run s (i+1)).board (run s (i+1)).pos) (run s (i+1)).dir) = _
      rw [hwhite,hpos,hd]
      rfl
    have hu' := hs (i+1+1) (by rw [hn]; simp only [move]; omega)
      (by rw [hn]; simp only [move]; omega)
    rw [hn,WhiteBarrier.move_y,he] at hu'
    simp only [WhiteBarrier.dy] at hu'
    omega
  · omega

/-- Local detector interface. The white region starts at S+1. -/
def EastDetector : Prop :=
  ∀ {s : State} {S : Int} {N : Nat}, s.pos.1 < S+1 →
    (∀ p : Point, S+1 ≤ p.1 → s.board p = false) → S+14 ≤ (run s N).pos.1 →
    (¬∃ T, StandardHighwayFrom s T (2,-2)) →
    ∃ i j, (i ≤ N ∧ S ≤ (run s i).pos.1 ∧ (run s i).pos.1 ≤ S+14) ∧
      (j ≤ N ∧ S ≤ (run s j).pos.1 ∧ (run s j).pos.1 ≤ S+14) ∧
      weight (run s i).pos + 12 ≤ weight (run s j).pos

theorem aligned (hd : EastDetector)
    (h0 : s.pos.1 < S) (hw : ∀ p : Point, S ≤ p.1 → s.board p = false)
    (ha : B%2 = axisParity s)
    (hs : ∀ t, S ≤ (run s t).pos.1 → (run s t).pos.1 ≤ S+14 →
      B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+12)
    (he : Unbounded s false) : ∃ T, StandardHighwayFrom s T (2,-2) := by
  obtain ⟨n,hn⟩ := he (S+14)
  obtain ⟨N,_,hN,hmin⟩ := least_witness (fun i => S+14 ≤ (run s i).pos.1) n hn
  apply Classical.byContradiction
  intro hf
  obtain ⟨i,j,⟨_,hi,hi'⟩,⟨hj,hj₀,hj₁⟩,hgap⟩ :=
    hd (S := S) (by omega : s.pos.1 < S+1) (fun p hp => hw p (by omega)) hN hf
  have hl := (hs i hi hi').1
  have hu := top_trim (B := B+12) h0 hw (by omega) (fun t l u => (hs t l u).2)
    (j := j) (fun k hk => by have := hmin k (by omega); omega) hj₀ hj₁
  omega

end LangtonsAnt.Oblique.Tilt
