import LowDirections

/-!
# Eventual lower bounds on the black count

The unconditional floor of three uses only the release's blank highway.
A floor of four is reduced to a finite single-obstacle test; alternatively
the release's single-black theorem can be supplied directly as a parameter.
No assumption is made about the subsequent orbit of the original seed.
-/
namespace LangtonsAnt.LowBlack
open Cluster TimeReversal

def Floor (s : State) (k : Nat) : Prop :=
  ∃ T, ∀ n ≥ T, ∀ xs : List Point, (∀ p, (run s n).board p = true → p ∈ xs) →
    k ≤ xs.length

variable {s : State}

theorem floor_of_no_cluster {k : Nat} (hf : FiniteSupport s.board)
    (h : Cluster s k → False) : Floor s (k+1) := by
  have hn : ¬ Cofinal (fun n => Few (run s n) k) := fun hc =>
    (cluster_exists hf hc).elim h
  simp only [Cofinal,Classical.not_forall,not_exists,not_and] at hn
  obtain ⟨T,hT⟩ := hn
  exact ⟨T,fun n hn xs hx => Nat.lt_of_not_le (fun hl => hT n hn ⟨xs,hl,hx⟩)⟩

/-- For every finite initial seed, after some finite time the black
support always contains at least three different cells. -/
theorem eventual_three (hf : FiniteSupport s.board) : Floor s 3 := by
  apply floor_of_no_cluster (k := 2) hf
  intro c
  have h := c.deficit hf
  have hn : c.marks = [] := List.length_eq_zero_iff.mp (by omega)
  have := c.blank_deficit hf hn
  omega

/-- A singleton seed, represented directly to avoid importing the
large early-cell certificate family into the lightweight check. -/
def one (p : Point) (d : Direction) (q : Point) : State :=
  ⟨fun z => decide (z = q),p,d⟩

theorem floor_of_one_escape (hf : FiniteSupport s.board)
    (h : ∀ p d q, CornerEscape (one p d q) ∨ CornerEscape (back (one p d q))) :
    Floor s 4 := by
  apply floor_of_no_cluster (k := 3) hf
  intro c
  have hl := c.deficit hf
  cases he : c.marks with
  | nil => have := c.blank_deficit hf he;omega
  | cons q qs =>
    rw [he,List.length_cons] at hl
    have hn : qs = [] := List.length_eq_zero_iff.mp (by omega)
    subst qs
    have hu : c.core = one c.pos c.dir q := by simp [Cluster.core,he,one]
    have ht := c.corner_deficit hf (by rw [hu];exact h _ _ _)
    rw [he,List.length_cons] at ht
    omega

/-- The antecedent is definitionally the statement of the release's
singleBlackAt_standard. -/
theorem eventual_four_of_single (hf : FiniteSupport s.board)
    (h : ∀ p d q, EventuallyStandard (one p d q)) : Floor s 4 :=
  floor_of_one_escape hf (fun p d q => Or.inl (standard_corner (h p d q)))

def Hits (u : State) (q : Point) : Prop := ∃ j, (run u j).pos = q

theorem white_corner (p : Point) (d : Direction) : CornerEscape (whiteAt p d) := by
  have hv : DiagonalDrift (rotatePoint d (-2,-2)) := by
    cases d <;> unfold DiagonalDrift <;> decide
  exact (advances (whiteAt_standard p d).1 hv).corner

theorem avoid_one {p q : Point} {d : Direction} (h : ¬ Hits (whiteAt p d) q) :
    CornerEscape (one p d q) := by
  intro R
  obtain ⟨T,hT⟩ := white_corner p d R
  refine ⟨T,fun i hi => ?_⟩
  have hp : (run (one p d q) i).pos = (run (whiteAt p d) i).pos := by
    apply track (v := one p d q) (u := whiteAt p d) rfl rfl
    intro j _
    have hn : (run (whiteAt p d) j).pos ≠ q := fun he => h ⟨j,he⟩
    change decide (_ = q) = false
    exact decide_eq_false hn
  rw [hp]
  exact hT i hi

/-- The only obstacle positions needing a test are in the spatial
intersection of the two blank traces. That intersection is finite. -/
theorem overlap_finite (p : Point) (d : Direction) :
    ∃ xs : List Point, ∀ q, Hits (whiteAt p d) q → Hits (back (whiteAt p d)) q → q ∈ xs := by
  obtain ⟨T,hT⟩ := blank_separate p d 0
  let pre := fun u : State => (List.range T).map fun i => (run u i).pos
  refine ⟨pre (whiteAt p d) ++ pre (back (whiteAt p d)),?_⟩
  rintro q ⟨i,hi⟩ ⟨j,hj⟩
  by_cases hm : i < T
  · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i,List.mem_range.mpr hm,hi⟩))
  by_cases hn : j < T
  · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨j,List.mem_range.mpr hn,hj⟩))
  exact ((hT i (by omega) j (by omega)).2.2.1 (congrArg Prod.fst (hi.trans hj.symm))).elim

theorem overlap_suffices (p q : Point) (d : Direction)
    (h : Hits (whiteAt p d) q → Hits (back (whiteAt p d)) q →
      CornerEscape (one p d q) ∨ CornerEscape (back (one p d q))) :
    CornerEscape (one p d q) ∨ CornerEscape (back (one p d q)) := by
  by_cases ha : Hits (whiteAt p d) q
  · by_cases hb : Hits (back (whiteAt p d)) q
    · exact h ha hb
    · exact Or.inr (avoid_one (p := move p (oppositeC d)) (d := oppositeC d) hb)
  · exact Or.inl (avoid_one ha)

end LangtonsAnt.LowBlack
