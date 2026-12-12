import LocalDelay

/-!
# A finite rectangle trigger independent of the width-ten roster

The ant may move freely west of X−1. Up to the first arrival at Y, the
only restricted positions are those in the finite column interval
[X−1,Y]. Crossing Y is horizontal, so permissible vertical-rim trimming
also holds at the last instant, without an additional checked step.
-/

namespace LangtonsAnt.WhiteBarrier.RecordDelay.Local
open EastExcursionReplay
open WidthTen (BandGuard RectangleGuard ClearBand CellMask Corridor AtSeed)

variable {s : State} {X Y B H : Int} {N : Nat}

/-- The first instant at the far edge is itself a horizontal arrival.
In particular no extra step after this time is required. -/
theorem first_door (hw : s.pos.1 < X) (hxy : X ≤ Y)
    (hg : RectangleGuard s X Y B H N) (he : Y ≤ (run s N).pos.1) :
    ∃ M, M+1 ≤ N ∧ (run s (M+1)).pos.1 = Y ∧ (run s (M+1)).dir = .east ∧
      BandGuard s X B H (M+1) := by
  obtain ⟨t,ht,hx,hmin⟩ := least_witness (fun t => East Y (run s t)) N he
  cases t with
  | zero =>
    change Y ≤ s.pos.1 at hx
    omega
  | succ M =>
    have hpose := crossing_pose (s:=s) (X:=Y) (e:=M) ⟨hmin M (by omega),hx⟩
    have hy : (run s (M+1)).pos.1 = Y := congrArg Prod.fst hpose.1
    refine ⟨M,ht,hy,hpose.2,?_⟩
    intro j hj hl
    apply hg j (by omega) hl
    by_cases hj' : j = M+1
    · subst j; omega
    · have := hmin j (by omega)
      unfold East at this
      omega

/-- Neither a future step nor a prescribed parity is used. -/
theorem local_window (hw : s.pos.1 < X) (hxy : X ≤ Y)
    (hb : ClearBand s X B (B+11)) (hg : RectangleGuard s X Y B (B+11) N)
    (he : Y ≤ (run s N).pos.1) :
    ∃ D t, (D = B ∨ D = B+1) ∧ t ≤ N ∧ (run s t).pos.1 = Y ∧
      Window s (X+11) D t := by
  obtain ⟨M,hM,hy,hd,hg'⟩ := first_door hw hxy hg he
  obtain ⟨D,hD,ha,hmask,hc⟩ := WidthTen.local_eleven_to_ten hw hb hg'
  refine ⟨D,M+1,hD,hM,hy,by omega,?_,ha,?_⟩
  · rw [show X+11-10 = X+1 by omega]
    exact hmask
  · rw [show X+11-10 = X+1 by omega]
    intro j hj hfront
    by_cases hj' : j = M+1
    · subst j
      have hp := axisParity_run s (M+1)
      unfold axisParity at hp ha
      rw [hd] at hp
      change (weight (run s (M+1)).pos + 1)%2 = _ at hp
      have hbound := hg' (M+1) (by omega) (by omega)
      omega
    · exact hc j (by omega) hfront

#print axioms first_door
#print axioms local_window

/-- Costs are counted from the actual initial position; Y−X need not
be the total displacement. -/
theorem rectangle_delay (hw : s.pos.1 < X) (hxy : X ≤ Y)
    (hb : ClearBand s X B (B+11)) (hg : RectangleGuard s X Y B (B+11) N)
    (he : Y ≤ (run s N).pos.1) :
    2*(Y-s.pos.1) + 32*((Y-X-17).toNat : Int) ≤ (N:Int)+1 := by
  obtain ⟨D,t,_,ht,hy,a⟩ := local_window hw hxy hb hg he
  by_cases h : X+11 ≤ Y
  · have := delay a (by omega)
    omega
  · have := WidthTen.crossing_displacement s N
    omega

theorem rectangle_rate (hw : s.pos.1 < X)
    (hb : ClearBand s X B (B+11)) (hg : RectangleGuard s X Y B (B+11) N)
    (he : Y ≤ (run s N).pos.1) :
    34*(Y-X) ≤ (N:Int)+543 := by
  by_cases h : X ≤ Y
  · have := rectangle_delay hw h hb hg he
    omega
  · omega

/-- An exact test including the price of reaching the window. -/
theorem rectangle_trigger (hw : s.pos.1 < X) (hxy : X ≤ Y)
    (hb : ClearBand s X B (B+11)) (hg : RectangleGuard s X Y B (B+11) N)
    (he : Y ≤ (run s N).pos.1)
    (hfast : (N:Int)+1 < 2*(Y-s.pos.1) + 32*((Y-X-17).toNat : Int) +
        8*((Y-X-23).toNat : Int)) :
    ∃ D j, (D = B ∨ D = B+1) ∧ j ≤ N ∧ X+11 ≤ (run s j).pos.1 ∧ AtSeed D (run s j) := by
  obtain ⟨D,t,hD,ht,hy,a⟩ := local_window hw hxy hb hg he
  have h0 := rectangle_delay hw hxy hb hg he
  apply Classical.byContradiction
  intro hn
  have hnone : ∀ j, j ≤ t → X+11 ≤ (run s j).pos.1 → ¬ AtSeed D (run s j) :=
    fun j hj hx h => hn ⟨D,j,hD,by omega,hx,h⟩
  have := nonseed_delay a (by omega) hnone
  omega

theorem rectangle_seed (hw : s.pos.1 < X)
    (hb : ClearBand s X B (B+11)) (hg : RectangleGuard s X Y B (B+11) N)
    (he : Y ≤ (run s N).pos.1)
    (hfast : (N:Int)+727 < 42*(Y-X)) :
    ∃ D j, (D = B ∨ D = B+1) ∧ j ≤ N ∧ X+11 ≤ (run s j).pos.1 ∧ AtSeed D (run s j) :=
  rectangle_trigger hw (by omega) hb hg he (by omega)

theorem rectangle_standard (hw : s.pos.1 < X)
    (hb : ClearBand s X B (B+11)) (hg : RectangleGuard s X Y B (B+11) N)
    (he : Y ≤ (run s N).pos.1)
    (hfast : (N:Int)+727 < 42*(Y-X)) :
    ∃ T, StandardHighwayFrom s T (2,-2) := by
  obtain ⟨D,j,_,_,_,hy,hd,hmask⟩ := rectangle_seed hw hb hg he hfast
  obtain ⟨T,h⟩ := WidthTen.canonical_seed (s:=run s j) rfl hy hd hmask
  exact ⟨j+T,WidthTen.standard_of_suffix h⟩

#print axioms rectangle_delay
#print axioms rectangle_rate
#print axioms rectangle_trigger
#print axioms rectangle_seed
#print axioms rectangle_standard

end LangtonsAnt.WhiteBarrier.RecordDelay.Local
