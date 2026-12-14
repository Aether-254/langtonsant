import PassageTreeBounds

/-!
# Inverting the aligned empty-block criterion

The analytic threshold works uniformly in B. At individual horizons the
integer optimizer often certifies a considerably smaller sufficient M.
-/
namespace LangtonsAnt.FinitePassage.Span

theorem adaptive_blocks {s : State} {a b c d : Int} {T B M : Nat}
    (h : InkRectangle s a b c d) (hm : 2*axisLimit (B*M)<M)
    (hc : ∀ j<M, 0<(events s a b c d (T+B*j) B).length) :
    Witnessed s (T+B*M) := by
  apply Classical.byContradiction
  intro hn
  exact Nat.not_le.mpr hm (Nat.le_trans (blocks_count hc) (adaptive_events h hn))

theorem adaptive_quiet {s : State} {a b c d : Int} {T B M : Nat}
    (h : InkRectangle s a b c d) (hm : 2*axisLimit (B*M)<M)
    (hn : ¬Witnessed s (T+B*M)) :
    ∃ j<M, events s a b c d (T+B*j) B=[] := by
  apply Classical.byContradiction
  intro he
  apply hn
  apply adaptive_blocks h hm
  intro j hj
  exact List.length_pos_iff.mpr (fun hz => he ⟨j,hj,hz⟩)

theorem blocks_threshold {B M k : Nat} (hb : B<2*k-1)
    (hn : depthThreshold k≤B*M) : 2*axisLimit (B*M)<M := by
  have hp : 0<depthThreshold k := Nat.pow_pos (by omega)
  have hm : 0<M := by
    by_cases h : M=0
    · rw [h,Nat.mul_zero] at hn;omega
    omega
  have h := axis_scale hn
  apply Classical.byContradiction
  intro he
  have h1 := Nat.mul_lt_mul_of_pos_right hb hm
  have h2 := Nat.mul_le_mul_left (2*k-1) (Nat.le_of_not_gt he)
  rw [←Nat.mul_assoc,show (2*k-1)*2=4*k-2 by omega] at h2
  omega

def treeBlocks (B : Nat) : Nat := (depthThreshold ((B+3)/2)+B-1)/B

theorem treeBlocks_gate {B : Nat} (hb : 0<B) : 2*axisLimit (B*treeBlocks B)<treeBlocks B := by
  apply blocks_threshold (k := (B+3)/2) (by omega)
  unfold treeBlocks
  have hm := Nat.mod_lt (depthThreshold ((B+3)/2)+B-1) hb
  have hd := Nat.div_add_mod (depthThreshold ((B+3)/2)+B-1) B
  omega

theorem tree_quiet {s : State} {a b c d : Int} (h : InkRectangle s a b c d)
    (T B : Nat) (hb : 0<B) (hn : ¬Witnessed s (T+B*treeBlocks B)) :
    ∃ j<treeBlocks B, events s a b c d (T+B*j) B=[] :=
  adaptive_quiet h (treeBlocks_gate hb) hn

/-- These are sufficient block counts, not a minimality claim. -/
theorem block_examples :
    2*axisLimit (1*5)<5 ∧ 2*axisLimit (2*9)<9 ∧
    2*axisLimit (3*61)<61 ∧ 2*axisLimit (4*281)<281 ∧
    2*axisLimit (5*44869)<44869 ∧ 2*axisLimit (6*1032777)<1032777 ∧
    2*axisLimit (7*89635277293)<89635277293 ∧
    2*axisLimit (8*44572186081217)<44572186081217 :=
  by decide +kernel

theorem quiet_four {s : State} {a b c d : Int} (h : InkRectangle s a b c d)
    (T : Nat) (hn : ¬Witnessed s (T+1124)) :
    ∃ j<281, events s a b c d (T+4*j) 4=[] :=
  adaptive_quiet h block_examples.2.2.2.1 hn

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.adaptive_blocks
#print axioms LangtonsAnt.FinitePassage.Span.adaptive_quiet
#print axioms LangtonsAnt.FinitePassage.Span.blocks_threshold
#print axioms LangtonsAnt.FinitePassage.Span.treeBlocks_gate
#print axioms LangtonsAnt.FinitePassage.Span.tree_quiet
#print axioms LangtonsAnt.FinitePassage.Span.block_examples
#print axioms LangtonsAnt.FinitePassage.Span.quiet_four
