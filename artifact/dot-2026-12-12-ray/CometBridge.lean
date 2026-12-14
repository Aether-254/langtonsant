import CometPotential

/-!
# Physical admissibility of the mixed seam
-/
namespace LangtonsAnt.OddTransit.Comet
open TwoCellDiagonal Node
open Light (atRow lane score lane_vertical same_lane_iff)
variable {P : Nat} {r : Nat → Bool} {t : Int}

namespace Scene
variable (A : Scene P r t) (hk : 2 ≤ (wordDrift P r).1)
variable {x y u v : Node}

theorem strict (hl : lane P r (A.middle x)=lane P r (A.middle y))
    (ht : score P r (A.middle x)<score P r (A.middle y)) :
    (A.meter hk).before x y := by
  rw [A.gap_score,A.gap_score] at ht
  have he : lane P r (A.phase y)=lane P r (A.phase x) :=
    (lane_vertical (A.lt y) (A.out_axis y)).symm.trans
      (hl.symm.trans (lane_vertical (A.lt x) (A.out_axis x)))
  exact ⟨Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he),by
    simp only [meter];omega⟩

theorem intervenes (hx : A.link x u) (hy : A.link y v)
    (cx : lit A.z (x,u) = true) (cy : lit A.z (y,v) = true)
    (hl : lane P r (A.middle x)=lane P r (A.middle y))
    (hr : Drift.stableRank P r (A.middle x) < Drift.stableRank P r (A.middle y)) :
    ∃ q w, A.link q w ∧ lit A.z (q,w)=false ∧
      (A.meter hk).before x q ∧ (A.meter hk).before q y := by
  have ix := (A.into x).mp hx.1
  have iy := (A.into y).mp hy.1
  rw [A.color hx] at cx
  rw [A.color hy] at cy
  obtain ⟨i,hi,he,le,ci,s₁,s₂⟩ := Spark.black_between A.word A.zero hk
    (A.middle_lt x) (A.middle_lt y) (by simpa using cx) (by simpa using cy)
    (ix.trans iy.symm) hl hr
  obtain ⟨q,w,hqw,rfl⟩ := A.central hi (he.trans ix)
  exact ⟨q,w,hqw,by rw [A.color hqw,ci];rfl,
    A.strict hk le.symm s₁,A.strict hk (le.trans hl) s₂⟩

theorem between (hx : A.link x u) (hy : A.link y v)
    (cx : lit A.z (x,u) = true) (cy : lit A.z (y,v) = true)
    (hn : x ≠ y) (hl : (A.meter hk).k ∣ (A.meter hk).x y-(A.meter hk).x x) :
    ∃ q w, A.link q w ∧ lit A.z (q,w)=false ∧
      (((A.meter hk).before x q ∧ (A.meter hk).before q y) ∨
       ((A.meter hk).before y q ∧ (A.meter hk).before q x)) := by
  have hd : lane P r (A.phase y)=lane P r (A.phase x) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hl)
  have he : lane P r (A.middle x)=lane P r (A.middle y) :=
    (lane_vertical (A.lt x) (A.out_axis x)).trans
      (hd.symm.trans (lane_vertical (A.lt y) (A.out_axis y)).symm)
  have hc := (same_lane_iff A.zero).mpr ⟨((A.into x).mp hx.1).trans ((A.into y).mp hy.1).symm,he⟩
  have ne : Drift.stableRank P r (A.middle x) ≠ Drift.stableRank P r (A.middle y) := by
    intro eq
    have h := Drift.stableRank_injective_on_class (c:=wordPos r (A.middle y)) rfl A.word.2.1
      (Drift.mem_classPhases.mpr ⟨A.middle_lt x,hc⟩)
      (Drift.mem_classPhases.mpr ⟨A.middle_lt y,Drift.SameClass.refl _ _⟩) eq
    have ev := congrArg (prevPhase P) h
    unfold middle at ev
    rw [prevPhase_nextPhase (A.lt x),prevPhase_nextPhase (A.lt y)] at ev
    exact hn (A.inject ev)
  by_cases hp : Drift.stableRank P r (A.middle x)<Drift.stableRank P r (A.middle y)
  · obtain ⟨q,w,hqw,cl,ht⟩ := A.intervenes hk hx hy cx cy he hp
    exact ⟨q,w,hqw,cl,.inl ht⟩
  · obtain ⟨q,w,hqw,cl,ht⟩ := A.intervenes hk hy hx cy cx he.symm (by omega)
    exact ⟨q,w,hqw,cl,.inr ht⟩

theorem accept {l u : List Node} (g : A.flow.Draw l u)
    {al : Bool} (hal : (A.meter hk).Aligned ↔ al=true) :
    admit A.z al l u = true := by
  apply (A.meter hk).accept g.white hal
  · intro e he
    exact A.projection hk (g.sound he)
  · intro x hx hn
    exact A.from_white hk (g.white hx) hn
  · rintro ⟨x,y⟩ he hc
    obtain ⟨z,w,hw,cl,pr⟩ := A.echo hk (g.sound he) hc
    exact ⟨(z,w),g.complete hw,cl,pr⟩
  · rintro ⟨x,u⟩ hx ⟨y,v⟩ hy cx cy ne hl
    obtain ⟨q,w,hqw,cc,hb⟩ := A.between hk (g.sound hx) (g.sound hy) cx cy ne hl
    exact ⟨(q,w),g.complete hqw,cc,hb⟩

end Scene
end LangtonsAnt.OddTransit.Comet
