import RootLate

/-!
# Uniformity over all boards, sites and windows

For the global problem it suffices to consider a root at the origin
facing north. Finite boards suffice for any *fixed* horizon. A state
meeting the thresholds on every prefix may require infinite support.
-/

namespace LangtonsAnt.RangePower.Root
open Occupation (Vanishes)
noncomputable section

abbrev O : Point := (0,0)

def Canonical (s : State) : Prop := s.pos=O ∧ s.dir=.north

variable {s : State} {p : Point} {c L M : Nat}

theorem normalized (s : State) (p : Point) (h : s.pos=p) :
    Canonical (normalize s.dir p s) := by
  unfold Canonical
  constructor
  · simp [normalize,rotateState,translate,negPoint,addPoint,h,O,show ∀ x : Int, -x+x=0 by intro x;omega]
  · change rotateDir (inverseRotation s.dir) s.dir = .north
    cases s.dir <;> rfl

private theorem at_origin (s : State) (r : Direction) (p : Point) :
    (normalize r p s).pos=O ↔ s.pos=p := by
  change rotatePoint (inverseRotation r) (addPoint (negPoint p) s.pos)=(0,0) ↔ _
  have he : ∀ q, rotatePoint (inverseRotation r) q=(0,0) ↔ q=(0,0) := by
    intro q
    constructor
    · intro h
      have hu := congrArg (rotatePoint r) h
      simpa using hu
    · intro h
      simp [h]
  rw [he]
  simp only [Prod.ext_iff,negPoint,addPoint]
  omega

theorem normalized_visits (s : State) (p : Point) (n : Nat) :
    visits (normalize s.dir p s) n O = visits s n p := by
  unfold visits DiagonalStrip.visitTimes
  apply congrArg List.length
  apply List.filter_congr
  intro i _
  simp only [normalize_run,at_origin]

theorem Through.normalize (h : Through s p c L M) :
    Through (LangtonsAnt.normalize s.dir p s) O c L M := by
  intro i hi
  rw [normalized_visits]
  exact h i hi

theorem uniform_iff_test (hc : 0 < c) :
    UniformGap c L ↔ ∃ M, 0 < M ∧
      ∀ s, Canonical s → FiniteSupport s.board → ¬Through s O c L M := by
  constructor
  · rintro ⟨D,N,_,h⟩
    exact ⟨N+1,Nat.zero_lt_succ _,fun s _ _ ht =>
      incompatible (Nat.zero_lt_succ _) (ht _ (Nat.le_refl _)) (h s O _ (Nat.le_succ _))⟩
  · rintro ⟨M,hm,h⟩
    apply uniform_of_test hm
    intro s p ht
    obtain ⟨t,he,hf,_⟩ := realize (normalize s.dir p s) M
    have hp := normalized s p (start hc hm ht)
    exact h t ⟨he.1.symm.trans hp.1,he.2.1.symm.trans hp.2⟩ hf (he.through ht.normalize)

theorem no_uniform_iff (hc : 0 < c) :
    ¬UniformGap c L ↔ ∃ s, Canonical s ∧ Forever s O c L := by
  constructor
  · intro hn
    have he (i : Nat) : ∃ s, Canonical s ∧ Through s O c L (i+1) := by
      apply Classical.byContradiction
      intro hh
      exact hn ((uniform_iff_test hc).mpr
        ⟨i+1,Nat.zero_lt_succ _,fun s hs _ ht => hh ⟨s,hs,ht⟩⟩)
    let S i := Classical.choose (he i)
    obtain ⟨t,a,hp,_,_,ht,hf⟩ := compact_prefixes hc (p:=O) (L:=L) S
      (fun i => (Classical.choose_spec (he i)).2)
    obtain ⟨N,hN⟩ := ht []
    exact ⟨t,⟨hp,(hN N (Nat.le_refl _)).2.1.trans (Classical.choose_spec (he _)).1.2⟩,hf⟩
  · rintro ⟨s,_,hs⟩ ⟨D,N,_,h⟩
    exact incompatible (Nat.zero_lt_succ N) (hs _) (h s O _ (Nat.le_succ _))

/-- One cutoff for all boards and all queried sites. A window starting
at T is obtained by taking the state at time T as the initial state. -/
def Uniform : Prop :=
  ∀ L, ∃ N, ∀ s p, ∀ n ≥ N, L * visits s n p ≤ n

def UniformFinite : Prop :=
  ∀ L, ∃ N, ∀ s, FiniteSupport s.board → ∀ p, ∀ n ≥ N, L * visits s n p ≤ n

theorem uniform_finite : Uniform ↔ UniformFinite := by
  constructor
  · intro h L
    obtain ⟨N,hN⟩ := h L
    exact ⟨N,fun s _ => hN s⟩
  · intro h L
    obtain ⟨N,hN⟩ := h L
    refine ⟨N,?_⟩
    intro s p n hn
    obtain ⟨t,he,hf,_⟩ := realize s n
    rw [he.visits_eq (Nat.le_refl _)]
    exact hN t hf p n hn

theorem uniform_thresholds : Uniform ↔ ∀ L, UniformGap 1 L := by
  constructor
  · intro h L
    obtain ⟨N,hN⟩ := h (L+1)
    exact ⟨L+1,N,Nat.zero_lt_succ _,fun s p n hn => margin (hN s p n hn)⟩
  · intro h L
    obtain ⟨D,N,hd,hN⟩ := h L
    exact ⟨N,fun s p n hn => dilute hd (hN s p n hn)⟩

theorem uniform_pointwise :
    Uniform ↔ ∀ s, Canonical s → Vanishes (fun T _ => T=0) s O := by
  constructor
  · intro h s _ L
    obtain ⟨N,hN⟩ := h L
    refine ⟨N,?_⟩
    rintro T n hn rfl
    exact hN s O n hn
  · intro h
    rw [uniform_thresholds]
    intro L
    apply Classical.byContradiction
    intro hn
    obtain ⟨s,hs,hf⟩ := (no_uniform_iff (Nat.zero_lt_succ _)).mp hn
    obtain ⟨N,hN⟩ := h s hs (L+1)
    exact incompatible (Nat.zero_lt_succ N) (hf _) (margin (hN 0 _ (Nat.le_succ N) rfl))

end
end LangtonsAnt.RangePower.Root
