import RepriseGap

/-!
# Extracting a clean contained prefix at the original thresholds
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise

open Noisy Cost

variable {s : State} {w u : Nat → Bool} {z p : Box} {t m n L e k : Nat}

/-- Every one of k complete disjoint blocks has at least one mark. -/
theorem packed (h : ∀ j<k, ∃ i<L, u (L*j+i)=true) :
    k≤marks u (L*k) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [Nat.mul_succ,marks_add]
    obtain ⟨i,hi,hb⟩ := h k (by omega)
    have hm : 0<marks (fun i => u (L*k+i)) L :=
      List.length_pos_iff.mpr (List.ne_nil_of_mem
        (List.mem_filter.mpr ⟨List.mem_range.mpr hi,hb⟩))
    exact Nat.add_le_add (ih fun j hj => h j (by omega)) hm

theorem empty_block (h : marks u n≤e) (hn : L*(e+1)≤n) :
    ∃ j≤e, ∀ i<L, u (L*j+i)=false := by
  apply Classical.byContradiction
  intro hx
  have hg : ∀ j<e+1, ∃ i<L, u (L*j+i)=true := by
    intro j hj
    apply Classical.byContradiction
    intro hf
    exact hx ⟨j,by omega,fun i hi =>
      Bool.eq_false_iff.mpr (fun hb => hf ⟨i,hi,hb⟩)⟩
  have he := packed hg
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hn
  rw [hr,marks_add] at h
  omega

theorem harvest (hr : ∀ a, ∃ b≥a, b+m≤a+L ∧ ∀ i<m, w (b+i)=w i)
    (he : gap p z+errors s p w t n≤e) (hn : L*(e+1)≤n) :
    ∃ b, b+m≤L*(e+1) ∧ Reads s z (t+b) w m := by
  have hm := Nat.le_trans (transfer s z p w t n) he
  obtain ⟨j,hj,hg⟩ := empty_block (u:=fun i => w i != bit s z (t+i)) hm hn
  obtain ⟨b,hb,hl,hx⟩ := hr (L*j)
  have hu := Nat.mul_le_mul_left L hj
  refine ⟨b,by rw [Nat.mul_succ];omega,fun i hi => ?_⟩
  have hy := hg (b+i-L*j) (by omega)
  rw [show L*j+(b+i-L*j)=b+i by omega,hx i hi] at hy
  rw [Nat.add_assoc]
  exact Eq.symm (Classical.byContradiction (fun h => Bool.false_ne_true
    (hy.symm.trans (bne_iff_ne.mpr h))))

theorem exact_free (h : Reads s z t w n) : errors s z w t n=0 := by
  rw [match_errors h w]
  unfold mismatch marks
  rw [List.length_eq_zero_iff,List.filter_eq_nil_iff]
  simp

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.packed
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.empty_block
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.harvest
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.exact_free
