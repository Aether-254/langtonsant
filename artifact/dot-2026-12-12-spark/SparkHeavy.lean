import SparkLocal

/-!
# A heavy row cannot serve two paired fours without ten visits

A thin row facing a covered seam forces at least five oriented
departures at its other neighbor.  At a common neighbor of two
such pairs these departures have opposite signs, so are disjoint.
-/
namespace LangtonsAnt.OddTransit.Spark
open TwoCellDiagonal Wall
open Light (atRow prev_sep neighbor outer OpenEnd Face FourLabel)
variable {P : Nat} {r : Nat → Bool} {t : Int} {b : Bool}

def drain (P : Nat) (r : Nat → Bool) (t : Int) (b : Bool) : Prop :=
  visits P r (neighbor t b) ≤ 4 ∧ FourLabel P r (neighbor (neighbor t b) b) (!b)

theorem pack (A : OpenEnd P r t b) (hk : 2 ≤ (wordDrift P r).1) :
    ∃ u : List Nat, u.length=5 ∧ u.Nodup ∧
        ∀ i ∈ u, i ∈ layerPhases P r (neighbor t (!b)) ∧ outDir r i=north b := by
  obtain ⟨l,el,hn,hv⟩ := A.five hk
  let u := l.map (prevPhase P)
  have un : u.Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem
      (fun hi hj hd => prev_sep (hv _ hi).1 (hv _ hj).1 hd) hn
  have uv (i : Nat) (hi : i ∈ u) :
      i ∈ layerPhases P r (neighbor t (!b)) ∧ outDir r i=north b := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    obtain ⟨hp,he,hd⟩ := hv j hj
    refine ⟨mem_layerPhases.mpr ⟨prevPhase_lt hp,?_⟩,(outDir_prevPhase A.word.1 hp).trans hd⟩
    have hh := layer_wordPos_prevPhase_of_layer_zero A.word.1 A.zero hp
    unfold atRow at he
    rw [hd,he] at hh
    cases b <;> simp [layerDelta,north,outer,neighbor] at hh ⊢ <;> omega
  exact ⟨u,by simp [u,el],un,uv⟩

theorem dual (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1) (hl : botLayer P r < t-2) (hu : t+2 < topLayer P r)
    (ho : t%2=1) (hd : drain P r t false) (ha : drain P r t true) :
    10 ≤ visits P r t := by
  change visits P r (t-2) ≤ 4 ∧ FourLabel P r (t-2-2) true at hd
  change visits P r (t+2) ≤ 4 ∧ FourLabel P r (t+2+2) false at ha
  obtain ⟨L⟩ := Light.extract h hz hl (by omega) (by omega) hd.1
  obtain ⟨U⟩ := Light.extract h hz (by omega) hu (by omega) ha.1
  obtain ⟨F⟩ := hd.2
  obtain ⟨G⟩ := ha.2
  obtain ⟨A⟩ := Light.bare_above h hz hk (by omega) U G
  have eq : t-2-2+2=t-2 := by omega
  obtain ⟨B⟩ := Light.bare_below h hz hk (by omega) F (by rw [eq];exact L)
  obtain ⟨u,eu,un,uv⟩ := pack A hk
  obtain ⟨v,ev,vn,vv⟩ := pack B hk
  simp only [Bool.not_true,Bool.not_false,neighbor,↓reduceIte,Bool.false_eq_true,eq,
    show t-2+2=t by omega,show t+2-2=t by omega] at uv vv
  have dis : ∀ i ∈ u, ∀ j ∈ v, i ≠ j := by
    intro i i₁ j i₂ eqi
    subst j
    have h₁ := (uv i i₁).2
    have h₂ := (vv i i₂).2
    simp [north] at h₁ h₂
    grind
  have hn : (u++v).Nodup := List.nodup_append.mpr ⟨un,vn,dis⟩
  have sub : u++v ⊆ layerPhases P r t := by
    intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · exact (uv i hi).1
    · exact (vv i hi).1
  have := hn.length_le_of_subset sub
  simpa [visits,eu,ev] using this

end LangtonsAnt.OddTransit.Spark
