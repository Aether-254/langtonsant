import CometScene

/-!
# Cutting the circular order at the upward transit

In the cyclic order beginning at U the upper upward transit V must
precede the upper downward transit D. Until V, each visit is either
below the upper row or is entering it from below. This argument uses
the physical phase order, independently of the within-cell rank order.
-/
namespace LangtonsAnt.OddTransit.Comet
open TwoCellDiagonal Node
open Light (atRow)
variable {P : Nat} {r : Nat → Bool} {t : Int} {i j u : Nat}

def stamp (P u i : Nat) := if i < u then i+P-u else i-u

private theorem stamp_next (hu : u < P) (hi : i < P) (hne : nextPhase P i ≠ u) :
    stamp P u (nextPhase P i) = stamp P u i + 1 := by
  rw [nextPhase_eq_ite hi] at hne ⊢
  unfold stamp
  split <;> split <;> split <;> split at hne <;> omega

private theorem from_previous (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hi : i < P) (he : atRow r i = t+1) :
    atRow r (prevPhase P i) = t ∨ atRow r (prevPhase P i) = t+2 := by
  have hp := layer_wordPos_prevPhase_of_layer_zero h.1 hz hi
  unfold atRow at he ⊢
  have := layerDelta_unit (inDir r i)
  omega

private theorem to_next (hz : layer (wordDrift P r) = 0)
    (hi : i < P) (he : atRow r i = t+1) :
    atRow r (nextPhase P i) = t ∨ atRow r (nextPhase P i) = t+2 := by
  have hp := layer_wordPos_nextPhase_of_layer_zero hz hi
  unfold atRow at he ⊢
  have := layerDelta_unit (outDir r i)
  omega

namespace Scene
variable (A : Scene P r t) {x y z : Node}

def middle (x : Node) := nextPhase P (A.phase x)
def clock (x : Node) := stamp P (A.phase U) (A.phase x)
def link (x y : Node) := A.source x ∧ nextPhase P (A.middle x) = A.phase y

theorem middle_lt (x : Node) : A.middle x < P := nextPhase_lt A.word.period_pos

theorem reaches (h : A.link x y) : A.target y := by
  apply (A.from_gap y).mpr
  rw [← h.2, prevPhase_nextPhase (A.middle_lt x)]
  exact (A.into x).mp h.1

theorem ahead (h : A.source x) : ∃ y, A.link x y := by
  obtain ⟨y,hy⟩ := A.hit (nextPhase_lt A.word.period_pos)
    (to_next A.zero (A.middle_lt x) ((A.into x).mp h))
    (.inl (by rw [prevPhase_nextPhase (A.middle_lt x)];exact (A.into x).mp h))
  exact ⟨y,h,hy.symm⟩

theorem behind (h : A.target y) : ∃ x, A.link x y := by
  have hj := prevPhase_lt (A.lt y)
  have hh := (A.from_gap y).mp h
  obtain ⟨x,hx⟩ := A.hit (prevPhase_lt hj) (from_previous A.word A.zero hj hh)
    (.inr (by rw [nextPhase_prevPhase hj];exact hh))
  have hm : A.middle x = prevPhase P (A.phase y) := by
    unfold middle; rw [hx,nextPhase_prevPhase hj]
  exact ⟨x,(A.into x).mpr ((congrArg (atRow r) hm).trans hh),by rw [hm,nextPhase_prevPhase (A.lt y)]⟩

theorem central {i : Nat} (hi : i < P) (he : atRow r i = t+1) :
    ∃ x y, A.link x y ∧ A.middle x = i := by
  obtain ⟨x,hx⟩ := A.hit (prevPhase_lt hi) (from_previous A.word A.zero hi he)
    (.inr (by rw [nextPhase_prevPhase hi];exact he))
  have hm : A.middle x = i := by unfold middle; rw [hx,nextPhase_prevPhase hi]
  have hs : A.source x := (A.into x).mpr ((congrArg (atRow r) hm).trans he)
  obtain ⟨y,hy⟩ := A.ahead hs
  exact ⟨x,y,hy,hm⟩

theorem unstep (h : A.link x y) (e : A.link z y) : x = z := by
  have h₁ := congrArg (prevPhase P) (h.2.trans e.2.symm)
  rw [prevPhase_nextPhase (A.middle_lt x),prevPhase_nextPhase (A.middle_lt z)] at h₁
  have h₂ := congrArg (prevPhase P) h₁
  unfold middle at h₂
  rw [prevPhase_nextPhase (A.lt x),prevPhase_nextPhase (A.lt z)] at h₂
  exact A.inject h₂

theorem grows (h : A.link x y) : A.clock x < A.clock y := by
  have hn : A.middle x ≠ A.phase U := by
    intro he
    have hh : atRow r (A.middle x) = t+1 := (A.into x).mp h.1
    rw [he,A.layer_at] at hh
    simp [high] at hh; omega
  have hy : A.phase y ≠ A.phase U := by
    intro he
    have ey := A.inject he
    subst y
    have hh := A.target_cases (A.reaches h)
    simp [whites] at hh
  have h₁ : stamp P (A.phase U) (A.middle x) = A.clock x + 1 :=
    stamp_next (A.lt U) (A.lt x) hn
  have h₂ := stamp_next (A.lt U) (A.middle_lt x) (h.2.symm ▸ hy)
  rw [h.2,h₁] at h₂
  unfold clock at *
  omega

private def before (r : Nat → Bool) (t : Int) (i : Nat) :=
  atRow r i < t+2 ∨ atRow r i = t+2 ∧ alpha r i = false

theorem only_above {j : Nat} (hj : j < P) (he : atRow r j = t+2)
    (ha : alpha r j = false) (hb : beta r j = true) : A.phase V = j := by
  rcases A.hc j (mem_layerPhases.mpr ⟨hj,he⟩) (.inl ha) with h|h|h|h|h|h
  · exact h.symm
  · rw [h,A.hi.down_beta] at hb; contradiction
  · have hx := (A.bounce (x:=d) (by decide)).mpr (show alpha r A.hi.wu = false from h ▸ ha)
    change beta r A.hi.wu = false at hx
    rw [h,hx] at hb; contradiction
  · have hx := (A.bounce (x:=c) (by decide)).mpr (show alpha r A.hi.wd = false from h ▸ ha)
    change beta r A.hi.wd = false at hx
    rw [h,hx] at hb; contradiction

  · have ht : (t+2)%2=1 := by have := A.odd;omega
    have hc := black_of_through (mem_layerPhases.mpr ⟨hj,he⟩) ht
      (show alpha r j≠true by rw [ha];decide) hb
    rw [h,A.p.white] at hc;contradiction

  · have ht : (t+2)%2=1 := by have := A.odd;omega
    have hc := black_of_through (mem_layerPhases.mpr ⟨hj,he⟩) ht
      (show alpha r j≠true by rw [ha];decide) hb
    rw [h,A.q.white] at hc;contradiction

theorem before_next {j : Nat} (hj : j < P) (ha : before r t j) (hn : A.phase V ≠ j) :
    before r t (nextPhase P j) := by
  have no : ¬(atRow r j = t+2 ∧ alpha r j = false ∧ beta r j = true) :=
    fun ⟨he,h₁,h₂⟩ => hn (A.only_above hj he h₁ h₂)
  unfold before at *
  unfold atRow at *
  rw [layer_wordPos_nextPhase_of_layer_zero A.zero hj]
  have hnxt := inDir_nextPhase A.word.1 hj
  cases hd : outDir r j <;>
    simp [alpha,beta,hnxt,hd,layerDelta] at no ha ⊢ <;> grind

theorem before_clock {j : Nat} (hj : j < P) (hc : stamp P (A.phase U) j ≤ A.clock V) :
    before r t j := by
  suffices aux : ∀ n j, j < P → stamp P (A.phase U) j ≤ A.clock V →
      stamp P (A.phase U) j < n → before r t j from aux _ j hj hc (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro j hj hc hn;omega
  | succ n ih =>
    intro j hj hc hn
    by_cases he : j = A.phase U
    · left;rw [he,A.layer_at];simp [high];omega
    have hs := stamp_next (A.lt U) (prevPhase_lt hj) (by rw [nextPhase_prevPhase hj];exact he)
    rw [nextPhase_prevPhase hj] at hs
    have hp := ih (prevPhase P j) (prevPhase_lt hj) (by omega) (by omega)
    have hne : A.phase V ≠ prevPhase P j := by
      intro hh
      unfold clock at hc
      rw [hh] at hc
      omega
    simpa [nextPhase_prevPhase hj] using A.before_next (prevPhase_lt hj) hp hne

theorem ordered : A.clock V < A.clock D := by
  by_cases h : A.clock V < A.clock D
  · exact h
  have hd := A.before_clock (A.lt D) (Nat.le_of_not_gt h)
  have he : atRow r (A.phase D) = t+2 := A.layer_at D
  have ha : alpha r (A.phase D) = true := A.hi.down_alpha
  simp [before,he,ha] at hd

def flow : Flow where
  stamp := A.clock
  step := A.link
  starts _ h := A.ahead (A.starts h)
  source h := A.source_cases h.1
  target h := A.target_cases (A.reaches h)
  forward h hw := A.ahead ((A.bounce hw).mpr (A.reaches h))
  backward h hw := A.behind ((A.bounce hw).mp h.1)
  unique h e := A.inject (h.2.symm.trans e.2)
  inject h e := A.unstep h e
  grows h := A.grows h
  order := A.ordered

theorem occurs {l u : List Node} (g : A.flow.Draw l u) (hw : x ∈ whites) :
    x ∈ l++u ↔ A.source x := by
  constructor
  · intro h
    rcases List.mem_append.mp h with hl|hr
    · obtain ⟨i,_,hx⟩ := g.up.prev (List.mem_append.mpr (.inl hl))
      exact (A.bounce hw).mpr (A.reaches hx)
    · obtain ⟨i,_,hx⟩ := g.down.prev (List.mem_append.mpr (.inl hr))
      exact (A.bounce hw).mpr (A.reaches hx)
  · intro h
    obtain ⟨y,hy⟩ := A.ahead h
    rcases g.live hy with rfl|rfl|hi
    · simp [whites] at hw
    · simp [whites] at hw
    · exact hi

end Scene
end LangtonsAnt.OddTransit.Comet
