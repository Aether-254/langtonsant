import TerminalCompact

/-!
# Finite verification of one candidate

Both dimensions of the patch are finite. The mirror compares all
potentially black cells on either side, not just the cells read during
the period. This is an executable exact criterion, not a report of an
exhaustive search over all patches.
-/

namespace LangtonsAnt.FreshPieces

variable {f : Patch} {P : Nat} {y : Int}

def visibleCells (f : Patch) (P : Nat) : List Point :=
  patchCells ++ (List.range P).map (fun i => (run (patchState f) i).pos)

theorem visible_mem {r : Point} (hb : (run (patchState f) P).board r=true) :
    r∈visibleCells f P := by
  have all (n : Nat) (hn : n≤P) (h : (run (patchState f) n).board r=true) :
      r∈visibleCells f P := by
    induction n with
    | zero => exact List.mem_append.mpr (.inl (patch_mem h))
    | succ n ih =>
      by_cases he : r=(run (patchState f) n).pos
      · exact List.mem_append.mpr (.inr
          (List.mem_map.mpr ⟨n,List.mem_range.mpr (by omega),he.symm⟩))
      · change flip (run (patchState f) n).board (run (patchState f) n).pos r=true at h
        rw [flip_other _ he] at h
        exact ih (by omega) h
  exact all P (Nat.le_refl _) hb

def mirrorSites (f : Patch) (P : Nat) (v : Point) : List Point :=
  patchCells ++ (visibleCells f P).map (fun r => subPoint r v)

def verifyPatch (f : Patch) (P : Nat) (y : Int) : Bool :=
  let s := patchState f
  let t := run s P
  let v : Point := (3,y)
  (List.range P).all (fun i => decide (0≤(run s i).pos.1)) &&
    decide (t.pos=v) && decide (t.dir=.east) &&
      (mirrorSites f P v).all (fun r =>
        decide (r.1<0) || t.board (addPoint r v)==s.board r)

theorem verifyPatch_iff :
    verifyPatch f P y=true ↔ EasternTile (patchState f) 0 P (3,y) := by
  simp only [verifyPatch,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Bool.or_eq_true,beq_iff_eq,List.mem_range]
  constructor
  · rintro ⟨⟨⟨hi,hp⟩,hd⟩,hb⟩
    refine ⟨hi,?_,hd,?_⟩
    · change (run (patchState f) P).pos=addPoint (0,0) (3,y)
      rw [zero_addPoint,hp]
    intro r hr
    by_cases hm : r∈mirrorSites f P (3,y)
    · exact (hb r hm).resolve_left (by omega)
    have h₁ : (patchState f).board r=false := by
      apply Bool.eq_false_iff.mpr
      intro h
      exact hm (List.mem_append.mpr (.inl (patch_mem h)))
    have h₂ : (run (patchState f) P).board (addPoint r (3,y))=false := by
      apply Bool.eq_false_iff.mpr
      intro h
      apply hm
      refine List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,visible_mem h,?_⟩))
      apply Prod.ext <;> simp only [addPoint,subPoint] <;> omega
    exact h₂.trans h₁.symm
  · intro a
    have hp := a.mirror.1
    change (run (patchState f) P).pos=addPoint (0,0) (3,y) at hp
    rw [zero_addPoint] at hp
    refine ⟨⟨⟨a.inside,hp⟩,a.mirror.2.1⟩,?_⟩
    intro r _
    by_cases hr : r.1<0
    · exact .inl hr
    · exact .inr (a.mirror.2.2 r (by omega))

/-- All quantification on the right is over a finite type; no trajectory
beyond P steps is used by the Boolean verifier. -/
theorem three_column_finite_iff (hp : 0<P) (hP : P≤134) (y : Int) :
    (∃ (s : State) (T : Nat), FiniteSupport s.board ∧ HighwayFrom s T P (3,y)) ↔
    (∃ f : Patch, verifyPatch f P y=true) := by
  rw [three_column_patch_iff hp hP y]
  exact exists_congr fun _ => verifyPatch_iff.symm

#print axioms verifyPatch_iff
#print axioms three_column_finite_iff

end LangtonsAnt.FreshPieces
