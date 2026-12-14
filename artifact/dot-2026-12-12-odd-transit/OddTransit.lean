import TwoCellDiagonalExtremal

/-!
# Four visits to each strictly interior odd layer

No bound on the period or the number of lanes is used.  The word frame
starts facing north, and odd means odd `x+y`, or equivalently even depth
from either wall.  At such a layer both through directions require black
reads. Each of those reads can be charged to the preceding white read in
the full translation class. Stable rank, not the phase index, records
their order: the white read need not lie earlier in the original period.
-/

namespace LangtonsAnt.OddTransit
variable {P : Nat} {r : Nat → Bool} {t : Int}

private def before (s : Bool) (r : Nat → Bool) (t : Int) (i : Nat) : Prop :=
  (if s then layer (wordPos r i) < t else t < layer (wordPos r i)) ∨
  layer (wordPos r i) = t ∧ alpha r i ≠ s

private theorem next_before {s : Bool} {i : Nat} (hi : before s r t i)
    (hx : ¬(layer (wordPos r i) = t ∧ alpha r i ≠ s ∧ beta r i = s)) :
    before s r t (i+1) := by
  have ha : inDir r (i+1) = outDir r i := rfl
  unfold before at *
  rw [layer_wordPos_succ]
  cases s <;> cases hb : outDir r i <;>
    simp [alpha, beta, ha, hb, layerDelta] at hi hx ⊢ <;> grind

/-- There is a through visit in each direction: `true` up, `false` down. -/
theorem through (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hl : botLayer P r < t) (hu : t < topLayer P r) (s : Bool) :
    ∃ i ∈ layerPhases P r t, alpha r i ≠ s ∧ beta r i = s := by
  apply Classical.byContradiction
  intro no
  have mono {i j : Nat} (hij : i ≤ j) (hj : j ≤ P) (ha : before s r t i) :
      before s r t j := by
    induction j with
    | zero => exact (show i = 0 by omega) ▸ ha
    | succ j ih =>
      by_cases hh : i = j + 1
      · exact hh ▸ ha
      apply next_before (ih (by omega) (by omega))
      rintro ⟨ht,hi,hb⟩
      exact no ⟨j, mem_layerPhases.mpr ⟨by omega,ht⟩,hi,hb⟩
  have cycle : before s r t P ↔ before s r t 0 := by
    have ha : inDir r P = inDir r 0 := h.1
    have hb : layer (wordPos r P) = layer (wordPos r 0) := hz
    simp only [before, alpha, ha, hb]
  obtain ⟨i,hi,ei⟩ := exists_topLayer_phase (w:=r) h.period_pos
  obtain ⟨j,hj,ej⟩ := exists_botLayer_phase (w:=r) h.period_pos
  cases s
  · have start : before false r t i := Or.inl (by simpa [ei] using hu)
    have stop := mono (Nat.zero_le j) (by omega) (cycle.mp (mono (by omega) (Nat.le_refl P) start))
    simp [before,ej] at stop
    omega
  · have start : before true r t j := Or.inl (by simpa [ej] using hl)
    have stop := mono (Nat.zero_le i) (by omega) (cycle.mp (mono (by omega) (Nat.le_refl P) start))
    simp [before,ei] at stop
    omega

theorem black_of_through {i : Nat} {s : Bool}
    (hi : i ∈ layerPhases P r t) (ht : t % 2 = 1)
    (ha : alpha r i ≠ s) (hb : beta r i = s) : r i = true := by
  have hh := (inDir_horizontal_iff r i).mpr ((mem_layerPhases.mp hi).2.symm ▸ ht)
  cases s <;> cases hd : inDir r i <;> cases hc : r i <;>
    simp [alpha, beta, outDir, hd, hc, Direction.horizontal, turn,
      Direction.right, Direction.left] at hh ha hb ⊢

/-- Stable-rank predecessor on the translating quotient. -/
def predecessor (P : Nat) (r : Nat → Bool) (i u : Nat) : Prop :=
  Drift.SameClass (wordDrift P r) (wordPos r u) (wordPos r i) ∧
  Drift.stableRank P r u + 1 = Drift.stableRank P r i

theorem white_predecessor (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    {i : Nat} (hi : i ∈ layerPhases P r t) (hb : r i = true) :
    ∃ u ∈ layerPhases P r t, r u = false ∧ predecessor P r i u := by
  obtain ⟨hiP,hiL⟩ := mem_layerPhases.mp hi
  have ho := Drift.consistentWord_stableRank_color h hiP
  rw [hb, eq_comm, decide_eq_true_eq] at ho
  have hiC : i ∈ Drift.classPhases (wordDrift P r) P r (wordPos r i) :=
    Drift.mem_classPhases.mpr ⟨hiP,Drift.SameClass.refl _ _⟩
  have hiB := Drift.stableRank_lt_class_length rfl h.2.1 hiC
  obtain ⟨u,hu,hue⟩ := Drift.stableRank_surjective_on_class (r:=Drift.stableRank P r i - 1)
    (c:=wordPos r i) rfl h.2.1 (by omega)
  obtain ⟨huP,huc⟩ := Drift.mem_classPhases.mp hu
  refine ⟨u,mem_layerPhases.mpr ⟨huP,(TwoCellDiagonal.layer_eq_of_sameClass hz huc).trans hiL⟩,
    ?_, huc, by omega⟩
  rw [Drift.consistentWord_stableRank_color h huP, decide_eq_false_iff_not]
  omega

theorem predecessor_injective (h : ConsistentWord P r) {i j u : Nat}
    (hi : i < P) (hj : j < P) (ha : predecessor P r i u) (hb : predecessor P r j u) : i = j := by
  apply Drift.stableRank_injective_on_class (c:=wordPos r u) rfl h.2.1
  · exact Drift.mem_classPhases.mpr ⟨hi,ha.1.symm⟩
  · exact Drift.mem_classPhases.mpr ⟨hj,hb.1.symm⟩
  · exact ha.2.symm.trans hb.2

/-- An interior odd layer contains two distinct through reads and two distinct
    white predecessors. The four phases may belong to a single lane. -/
theorem four (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hl : botLayer P r < t) (hu : t < topLayer P r) (ht : t % 2 = 1) :
    4 ≤ (layerPhases P r t).length := by
  obtain ⟨i,hi,ai,bi⟩ := through h hz hl hu true
  obtain ⟨j,hj,aj,bj⟩ := through h hz hl hu false
  have ci := black_of_through hi ht ai bi
  have cj := black_of_through hj ht aj bj
  obtain ⟨u,hui,cu,pu⟩ := white_predecessor h hz hi ci
  obtain ⟨v,hvj,cv,pv⟩ := white_predecessor h hz hj cj
  have nij : i ≠ j := by grind
  have nuv : u ≠ v := by
    rintro rfl
    exact nij (predecessor_injective h (mem_layerPhases.mp hi).1
      (mem_layerPhases.mp hj).1 pu pv)
  have hn : [i,j,u,v].Nodup := by simp; grind
  have hs : [i,j,u,v] ⊆ layerPhases P r t := by
    intro a ha
    simp at ha
    rcases ha with rfl|rfl|rfl|rfl <;> assumption
  exact hn.length_le_of_subset hs

end LangtonsAnt.OddTransit
