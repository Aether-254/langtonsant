import AdaptivePoint

/-!
# Removing both diagonal extremes

Extract two occurrences even when weights coincide. The outer sites
have rank zero, and all other ranks go down by at most one. The
arguments count list entries, so repetitions need no preprocessing.
-/

namespace LangtonsAnt.RangePower.Root.Adaptive
open Cone (count)
noncomputable section

variable {A B : List Point} {p q : Point} {d : Nat}

theorem extract (f : Point → Int) (A : List Point) (ha : A≠[]) :
    ∃ p B, A.Perm (p::B) ∧ ∀ z∈B, f p≤f z := by
  induction A with
  | nil => contradiction
  | cons x xs ih =>
    by_cases hz : xs=[]
    · subst xs;exact ⟨_,_,List.Perm.refl _,by simp⟩
    obtain ⟨p,B,hp,hb⟩ := ih hz
    by_cases he : f x≤f p
    · refine ⟨x,xs,List.Perm.refl _,?_⟩
      intro q hq
      rcases List.mem_cons.mp (hp.mem_iff.mp hq) with rfl|hq
      · exact he
      · exact Int.le_trans he (hb _ hq)
    · refine ⟨p,x::B,(hp.cons x).trans (List.Perm.swap _ _ _),?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · omega
      · exact hb _ hq

theorem extremes (ha : 2≤A.length) :
    ∃ p q B, A.Perm (p::q::B) ∧ weight p≤weight q ∧
      ∀ z∈B, weight p≤weight z ∧ weight z≤weight q := by
  obtain ⟨p,C,hp,hc⟩ := extract weight A (by intro h;rw [h] at ha;contradiction)
  have := hp.length_eq
  obtain ⟨q,B,hq,hb⟩ := extract (fun z => -weight z) C (by
    intro h;rw [h,List.length_cons,List.length_nil] at this;omega)
  have ht (z : Point) (hz : z∈q::B) := hc z (hq.mem_iff.mpr hz)
  refine ⟨p,q,B,hp.trans (hq.cons _),ht _ (by simp),?_⟩
  intro z hz
  have := hb z hz
  exact ⟨ht _ (List.mem_cons_of_mem _ hz),by omega⟩

theorem perm_rank (h : A.Perm B) (p : Point) : rank A p=rank B p := by
  unfold rank above below count
  rw [(h.filter _).length_eq,(h.filter _).length_eq]

theorem edges (hpq : weight p≤weight q)
    (h : ∀ z∈B, weight p≤weight z ∧ weight z≤weight q) :
    rank (p::q::B) p=0 ∧ rank (p::q::B) q=0 ∧
      ∀ z∈B, rank (p::q::B) z ≤ rank B z+1 := by
  have ez (P : Point → Prop) (hn : ∀ z∈B, ¬P z) : count B P=0 := by
    unfold count
    rw [List.filter_eq_nil_iff.mpr (by intro z hz;simp [hn z hz])]
    rfl
  have ep := ez (fun z => weight z<weight p) (fun z hz => Int.not_lt_of_ge (h z hz).1)
  have eq := ez (fun z => weight q<weight z) (fun z hz => Int.not_lt_of_ge (h z hz).2)
  simp only [rank,above,below,Cone.cons,ep,eq]
  refine ⟨by simp [Int.not_lt_of_ge hpq],by simp [Int.not_lt_of_ge hpq],?_⟩
  intro z hz
  obtain ⟨hl,hr⟩ := h z hz
  rw [ite_eq_right (Int.not_lt_of_ge hl),ite_eq_right (Int.not_lt_of_ge hr)]
  split <;> split <;> omega

end
end LangtonsAnt.RangePower.Root.Adaptive
