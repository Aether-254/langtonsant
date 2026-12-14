import PeelCharge

/-!
# Peeling two entries at a time

The reduced list depends only on the original list and the requested
number of deletions. It works simultaneously on every board and window.
-/

namespace LangtonsAnt.RangePower.Root.Peel
open Mouth (tally tally_le visits_eq)
open Phase (outside)
noncomputable section

private theorem extreme (f : Point → Int) (xs : List Point) (hn : 0 < xs.length) :
    ∃ p ys, xs.Perm (p::ys) ∧ ∀ z ∈ xs, f z ≤ f p := by
  induction xs with
  | nil => simp at hn
  | cons x xs ih =>
    by_cases he : xs=[]
    · subst xs
      exact ⟨x,[],.refl _,by simp⟩
    obtain ⟨p,ys,hp,hm⟩ := ih (List.length_pos_iff.mpr he)
    by_cases hu : f x ≤ f p
    · refine ⟨p,x::ys,(List.Perm.cons x hp).trans (List.Perm.swap _ _ _),?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hu
      · exact hm z hz
    · refine ⟨x,xs,.refl _,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact Int.le_refl _
      · have := hm z hz;omega

private theorem pop (xs : List Point) (hn : 2 ≤ xs.length) :
    ∃ p q ys, xs.Perm (p::q::ys) ∧ weight q ≤ weight p ∧
      ∀ z ∈ xs, weight q ≤ weight z ∧ weight z ≤ weight p := by
  obtain ⟨p,zs,hp,hh⟩ := extreme weight xs (by omega)
  have hl := hp.length_eq
  rw [List.length_cons] at hl
  obtain ⟨q,ys,hq,hu⟩ := extreme (fun z => -weight z) zs (by omega)
  have hw := hh q (hp.mem_iff.mpr (List.mem_cons_of_mem _
    (hq.mem_iff.mpr (List.mem_cons_self ..))))
  refine ⟨p,q,ys,hp.trans (List.Perm.cons _ hq),hw,?_⟩
  intro z hz
  refine ⟨?_,hh z hz⟩
  rcases List.mem_cons.mp (hp.mem_iff.mp hz) with rfl|hz
  · exact hw
  · have := hu z hz;omega

private theorem discard_pair {xs ys : List Point} {p q : Point}
    (hm : ∀ z ∈ xs, z=p ∨ z=q ∨ z∈ys)
    (hw : weight q ≤ weight p)
    (he : ∀ z ∈ xs, weight q ≤ weight z ∧ weight z ≤ weight p)
    (s : State) (n : Nat) : outside ys s n + 4 ≤ 3*(outside xs s n+4) := by
  have hh := opposite he hw s n
  unfold visits at hh
  rw [visits_eq,visits_eq] at hh
  have hu := tally_le (f:=fun z => z ∉ ys) (g:=fun z => z ∉ xs)
      (h:=fun z => z=p ∨ z=q)
      (by
        intro z hz
        by_cases hn : z ∈ xs
        · right
          rcases hm z hn with hu|hu|hu
          · exact Or.inl hu
          · exact Or.inr hu
          · exact False.elim (hz hu)
        · exact Or.inl hn) s n
  have hv := tally_le (f:=fun z => z=p ∨ z=q) (g:=fun z => z=p)
    (h:=fun z => z=q) (fun _ h => h) s n
  unfold outside at *
  omega

theorem one_pair (xs : List Point) :
    ∃ ys, ys ⊆ xs ∧ ys.length=xs.length-2 ∧
      ∀ s n, outside ys s n+4 ≤ 3*(outside xs s n+4) := by
  by_cases hn : 2 ≤ xs.length
  · obtain ⟨p,q,ys,hp,hw,he⟩ := pop xs hn
    refine ⟨ys,?_,?_,discard_pair (p:=p) (q:=q) (by
      intro z hz
      simpa only [List.mem_cons] using hp.mem_iff.mp hz) hw he⟩
    · intro z hz
      exact hp.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
    · have hl := hp.length_eq
      simp only [List.length_cons] at hl
      omega
  · match xs with
    | [] => exact ⟨[],by simp,rfl,fun _ _ => by omega⟩
    | [p] => exact ⟨[],by simp,rfl,discard_pair (p:=p) (q:=p) (by simp) (Int.le_refl _) (by simp)⟩
    | _::_::_ => simp [List.length_cons] at hn

theorem peel (xs : List Point) (k : Nat) :
    ∃ ys, ys ⊆ xs ∧ ys.length=xs.length-2*k ∧
      ∀ s n, outside ys s n+4 ≤ 3^k*(outside xs s n+4) := by
  induction k generalizing xs with
  | zero => exact ⟨xs,by simp,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨zs,hz,hl,he⟩ := one_pair xs
    obtain ⟨ys,hy,hm,hu⟩ := ih zs
    refine ⟨ys,fun z h => hz (hy h),by omega,?_⟩
    intro s n
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (hu s n) (Nat.mul_le_mul_left _ (he s n))

end
end LangtonsAnt.RangePower.Root.Peel
