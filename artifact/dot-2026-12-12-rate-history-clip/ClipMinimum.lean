import ClipHull

/-!
# The simultaneous pointwise and minimum-distance legal repair
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip

open Fit Grid

def debt (s : State) (z p : Box) (t n : Nat) :=
  (defects s p (hull p z) t n).length

variable {s : State} {p q z : Box} {t : Nat}

theorem forced (hz : Least s z) (hq : Legit s q)
    (h : bit s p t≠bit s (hull p z) t) : bit s p t≠bit s q t := by
  obtain ⟨hx,hy⟩ := (removed s p z t).mp h
  intro e
  have hf := ((keep s (hz.dominates hq) t).mp
    ((head_clamp s q t).trans (e.symm.trans hx))).1
  exact Bool.false_ne_true (hy.symm.trans hf)

theorem optimal (hz : Least s z) (hq : Legit s q) (p : Box) (t n : Nat) :
    debt s z p t n≤(defects s p q t n).length := by
  have hu : (defects s p (hull p z) t n).Nodup :=
    List.nodup_range.sublist List.filter_sublist
  apply hu.length_le_of_subset
  intro i hi
  obtain ⟨hi,hx⟩ := List.mem_filter.mp hi
  exact List.mem_filter.mpr ⟨hi,bne_iff_ne.mpr (forced hz hq (bne_iff_ne.mp hx))⟩

theorem anchor_max (s : State) (z p : Box) (t n : Nat) :
    debt s z p t n≤(defects s (anchor s) z t n).length := by
  have hu : (defects s p (hull p z) t n).Nodup :=
    List.nodup_range.sublist List.filter_sublist
  apply hu.length_le_of_subset
  intro i hi
  obtain ⟨hi,hx⟩ := List.mem_filter.mp hi
  obtain ⟨hp,hz⟩ := (removed s p z (t+i)).mp (bne_iff_ne.mp hx)
  exact List.mem_filter.mpr ⟨hi,bne_iff_ne.mpr
    (fun h => Bool.false_ne_true (hz.symm.trans (h.symm.trans (anchor_mark hp))))⟩

theorem anchor_attains (s : State) (z : Box) (t n : Nat) :
    debt s z (anchor s) t n=(defects s (anchor s) z t n).length := by
  have he (i : Nat) : bit s (hull (anchor s) z) i=bit s z i := by
    rw [intersection]
    cases h : bit s z i
    · simp
    rw [anchor_mark h];rfl
  simp only [debt,defects,he]

theorem bound (s : State) (z p : Box) (t n : Nat) :
    debt s z p t n≤gap (anchor s) z :=
  Nat.le_trans (anchor_max _ _ _ _ _) (History.bound _ _ _ _ _)

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.forced
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.optimal
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.anchor_max
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.anchor_attains
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.bound
