import RippleStop

/-!
# First visits after a change of finite prefix

For two trajectories whose read tails agree, their future equality
patterns of sites agree. The finitely many earlier queries can change
the first-visit indicator only finitely often: each such site can
spoof at most its first visit on the common tail. No assumption about
eventual escape, speed or finite support is needed.
-/
namespace LangtonsAnt.Ripple.Fibre

def Fresh (a : State) (i : Nat) := ∀ j, j<i → (run a j).pos≠(run a i).pos

variable {a b : State} {U V m n : Nat}

theorem canonical_coordinate (a : State) (i : Nat) :
    wordPos (readColor a) i =
      rotatePoint (inverseRotation a.dir) (addPoint (negPoint a.pos) (run a i).pos) := by
  have he : readColor (canonical a)=readColor a := funext (normalize_readColor a.dir a.pos a)
  rw [←he,wordPos_reads (canonical_pos _) (canonical_dir _),canonical,normalize_run]
  rfl

theorem same_site :
    wordPos (readColor a) m=wordPos (readColor a) n ↔ (run a m).pos=(run a n).pos := by
  rw [canonical_coordinate,canonical_coordinate]
  constructor
  · intro h
    have he := congrArg (rotatePoint a.dir) h
    rw [inverse_rotatePoint,inverse_rotatePoint] at he
    simpa only [subPoint_addPoint] using congrArg (fun p => subPoint p (negPoint a.pos)) he
  · intro h; rw [h]

theorem tail_site (h : readColor (run a U)=readColor (run b V)) (m n : Nat) :
    (run a (U+m)).pos=(run a (U+n)).pos ↔
    (run b (V+m)).pos=(run b (V+n)).pos := by
  rw [run_add,run_add,run_add,run_add,←same_site,←same_site,h]

theorem first_seen (a : State) (U : Nat) :
    ∃ K, ∀ i, K≤i → (Fresh a (U+i) ↔ Fresh (run a U) i) := by
  have prep (M : Nat) :
      ∃ K, ∀ j, j<M → (∃ r, (run a (U+r)).pos=(run a j).pos) →
        ∃ r, r<K ∧ (run a (U+r)).pos=(run a j).pos := by
    induction M with
    | zero => exact ⟨0,fun j hj => by omega⟩
    | succ M ih =>
      obtain ⟨K,hK⟩ := ih
      by_cases he : ∃ r, (run a (U+r)).pos=(run a M).pos
      · obtain ⟨r,hr⟩ := he
        refine ⟨K+r+1,?_⟩
        intro j hj hp
        by_cases h : j=M
        · subst j; exact ⟨r,by omega,hr⟩
        obtain ⟨t,ht,eq⟩ := hK j (by omega) hp
        exact ⟨t,by omega,eq⟩
      · refine ⟨K,?_⟩
        intro j hj hp
        by_cases h : j=M
        · subst j; exact False.elim (he hp)
        exact hK j (by omega) hp
  obtain ⟨K,hK⟩ := prep U
  refine ⟨K,?_⟩
  intro i hi
  constructor
  · intro hn j hj he
    exact hn (U+j) (by omega) (by simpa only [run_add] using he)
  · intro hn j hj he
    by_cases hm : j<U
    · obtain ⟨r,hr,eq⟩ := hK j hm ⟨i,he.symm⟩
      exact hn r (by omega) (by simpa only [run_add] using eq.trans he)
    · obtain ⟨r,rfl⟩ : ∃ r,j=U+r := ⟨j-U,by omega⟩
      exact hn r (by omega) (by simpa only [run_add] using he)

theorem exact_fresh (h : readColor a=readColor b) (i : Nat) :
    Fresh a i ↔ Fresh b i := by
  unfold Fresh
  simp only [ne_eq,←same_site,h]

theorem common_fresh (h : readColor (run a U)=readColor (run b V)) :
    ∃ N, ∀ i, N≤i → (Fresh a (U+i) ↔ Fresh b (V+i)) := by
  obtain ⟨K,hK⟩ := first_seen a U
  obtain ⟨L,hL⟩ := first_seen b V
  exact ⟨max K L,fun i hi => (hK i (by omega)).trans
    ((exact_fresh h i).trans (hL i (by omega)).symm)⟩

end LangtonsAnt.Ripple.Fibre
