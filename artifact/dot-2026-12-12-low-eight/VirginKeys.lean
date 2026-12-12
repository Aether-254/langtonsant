import VirginSides

/-!
# Quantitative control of unsuccessful returns

At a bounded head position, complete agreement on any one quadrant
outside a fixed finite set has only finitely many keys: pose, quadrant
and the ignored bits. A late return therefore presents four far
quadrant witnesses, hence two opposed four-mark frontiers.
-/
namespace LangtonsAnt.VirginCorner
open Hamming LowBlack

def VacantExcept (c : Board) (ps xs : List Point) (u : State) : Prop :=
  ∃ p ∈ ps, ∃ d ∈ dirs, ∃ r ∈ dirs, u.pos = p ∧ u.dir = d ∧
    ∀ q, Quadrant r u.pos q → q ∉ xs → u.board q = c q

theorem vacant_step {c : Board} {ps xs : List Point} {p : Point} {u : State}
    (h : VacantExcept c ps (p::xs) u) :
    VacantExcept c ps xs u ∨ VacantExcept (flip c p) ps xs u := by
  obtain ⟨x,hx,d,hd,r,hr,ha,hb,hm⟩ := h
  by_cases he : u.board p = c p
  · refine Or.inl ⟨x,hx,d,hd,r,hr,ha,hb,fun q hq ht => ?_⟩
    by_cases hg : q = p
    · exact hg ▸ he
    · exact hm _ hq (by simp [hg,ht])
  · refine Or.inr ⟨x,hx,d,hd,r,hr,ha,hb,fun q hq ht => ?_⟩
    by_cases hg : q = p
    · subst q
      rw [flip_same]
      cases hu : u.board p <;> cases hc : c p <;> simp [hu,hc] at he ⊢
    · rw [flip_other _ hg];exact hm _ hq (by simp [hg,ht])

theorem vacant_except_count (c : Board) (ps xs : List Point) (s : State) (n : Nat) :
    count (VacantExcept c ps xs) s n ≤ ps.length*16*2^xs.length := by
  induction xs generalizing c with
  | nil =>
    have he : VacantExcept c ps [] = vacant c ps := by
      funext u;simp [VacantExcept,vacant,Clear]
    rw [he,List.length_nil,Nat.pow_zero,Nat.mul_one]
    exact vacant_count c ps s n
  | cons p xs ih =>
    have h := count_cases (s := s) (n := n) (P := VacantExcept c ps (p::xs))
      (Q := VacantExcept c ps xs) (R := VacantExcept (flip c p) ps xs)
      (fun _ _ hp => vacant_step hp)
    have := ih c
    have := ih (flip c p)
    rw [List.length_cons,Nat.pow_succ,← Nat.mul_assoc]
    omega

def Miss (R : Nat) (u : State) := Small R u.pos ∧ ¬ Opposed u R

theorem miss_count {s : State} {R : Nat} (hs : Small R s.pos)
    (hf : ∀ p, s.board p = true → Small R p) (n : Nat) :
    count (Miss R) s n ≤ (square R).length*16*2^(square (R+1)).length := by
  refine Nat.le_trans ?_ (vacant_except_count (fun _ => false) (square R) (square (R+1)) s n)
  apply (show (slots (Miss R) s n).Nodup from List.nodup_range.filter _).length_le_of_subset
  intro i hi
  obtain ⟨hi,ht,hm⟩ := mem_slots.mp hi
  have hn : ¬ Witnesses (run s i) R := fun hw => hm (opposed hs ht hf hw)
  simp only [Witnesses,Classical.not_forall] at hn
  obtain ⟨r,hr⟩ := hn
  refine mem_slots.mpr ⟨hi,_,mem_square ht.1 ht.2,_,mem_dirs _,r,mem_dirs _,rfl,rfl,?_⟩
  exact fun q hq hx => Bool.eq_false_iff.mpr (fun he => hr ⟨q,hq,hx,he⟩)

theorem late_frontiers {s : State} {R : Nat} (hs : Small R s.pos)
    (hf : ∀ p, s.board p = true → Small R p) :
    ∃ T, ∀ n ≥ T, Small R (run s n).pos → Opposed (run s n) R := by
  obtain ⟨T,hT⟩ := eventual_avoid (miss_count hs hf)
  exact ⟨T,fun n hn hp => Classical.byContradiction fun hm => hT _ hn ⟨hp,hm⟩⟩

end LangtonsAnt.VirginCorner
