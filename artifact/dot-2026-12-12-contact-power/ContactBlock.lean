import ScaleFreeze

/-!
# Contact clocks on discrepancy sets

An undiscovered suffix of the initial discrepancies remains unchanged
on a *forward* time interval. To charge an aligned block, anchor at its
first exceptional hit. No prediction about the past of that hit is
needed, and no finite-support premise is used.
-/
namespace LangtonsAnt.Hamming.Contact
open Scales BoardTrace

/-- Either a smaller-radius hit, or at least k−j initial errors
that remain errors throughout the next L observations. -/
def Delayed (c : Board) (k j L : Nat) (u : State) : Prop :=
  if j+1=k then Ball c j u else
  Ball c k u ∧ ∃ xs : List Point, xs.Nodup ∧ xs.length=k-j ∧
    ∀ p ∈ xs, ∀ i < L, (run u i).board p ≠ c p

theorem earliest {L : Nat} {P : Nat → Prop} (h : ∃ i < L, P i) :
    ∃ i < L, P i ∧ ∀ j < i, ¬ P j := by
  induction L with
  | zero => obtain ⟨_,h,_⟩ := h;omega
  | succ L ih =>
    by_cases he : ∃ i < L, P i
    · obtain ⟨i,hi,hh,hm⟩ := ih he
      exact ⟨i,by omega,hh,hm⟩
    · obtain ⟨i,hi,hp⟩ := h
      have hm : L ≤ i := Nat.le_of_not_gt (fun h => he ⟨i,h,hp⟩)
      exact ⟨i,hi,hp,fun j hj hq => he ⟨j,by omega,hq⟩⟩

theorem delayed_block (c : Board) {k j : Nat} (hj : j ≤ k) (L : Nat) (s : State) :
    ∃ b : Board, count (Delayed c k j L) s L ≤ count (Ball b j) s L := by
  by_cases h : j+1=k
  · exact ⟨c,count_mono (fun _ _ hp => by simpa [Delayed,h] using hp)⟩
  by_cases he : ∃ i < L, Delayed c k j L (run s i)
  · obtain ⟨i,hi,hp,hm⟩ := earliest he
    rw [Delayed,ite_eq_right h] at hp
    obtain ⟨_,xs,hd,hl,hr⟩ := hp
    obtain ⟨b,hb⟩ := lower hd (show xs.length ≤ k by omega) c
    rw [show k-xs.length = j by omega] at hb
    refine ⟨b,count_mono (fun t ht hh => ?_)⟩
    have hit : i ≤ t := Nat.le_of_not_gt (fun h => hm t h hh)
    rw [Delayed,ite_eq_right h] at hh
    apply hb _ hh.1
    intro q hq
    have hz := hr q hq (t-i) (by omega)
    rwa [← run_add, Nat.add_sub_of_le hit] at hz
  · exact ⟨c,by rw [count_none (fun i hi hp => he ⟨i,hi,hp⟩)];exact Nat.zero_le _⟩

theorem discrepancy_set {c : Board} {u : State} {k : Nat} (h : Ball c k u) :
    ∃ xs : List Point, xs.Nodup ∧ xs.length ≤ k ∧
      ∀ p, p ∈ xs ↔ u.board p ≠ c p := by
  obtain ⟨ys,hl,hc⟩ := h
  have clean (ts : List Point) :
      ∃ xs : List Point, xs.Nodup ∧ ∀ p, p ∈ xs ↔ p ∈ ts ∧ u.board p ≠ c p := by
    induction ts with
    | nil => exact ⟨[],by simp⟩
    | cons q ts ih =>
      obtain ⟨xs,hd,hm⟩ := ih
      by_cases hq : u.board q ≠ c q
      · by_cases ht : q ∈ xs
        · refine ⟨xs,hd,fun p => ?_⟩
          by_cases he : p = q
          · subst p;simp [ht,hq]
          · simp [hm,he]
        · refine ⟨q::xs,List.nodup_cons.mpr ⟨ht,hd⟩,fun p => ?_⟩
          by_cases he : p = q
          · subst p;simp [hq]
          · simp [hm,he]
      · refine ⟨xs,hd,fun p => ?_⟩
        by_cases he : p = q
        · subst p;simp [hm,hq]
        · simp [hm,he]
  obtain ⟨xs,hd,hm⟩ := clean ys
  have hsub : xs ⊆ ys := fun p hp => ((hm p).mp hp).1
  refine ⟨xs,hd,Nat.le_trans (hd.length_le_of_subset hsub) hl,fun p => ?_⟩
  rw [hm]
  exact ⟨And.right,fun hp => ⟨hc p hp,hp⟩⟩

/-- A fresh comparison has exactly the same pose as the queried state. -/
def compareAt (b : Board) (u : State) : State := ⟨b,u.pos,u.dir⟩

theorem avoids {u : State} {b : Board} {xs : List Point} {L : Nat}
    (he : ∀ p, p ∈ xs ↔ u.board p ≠ b p)
    (hv : ∀ i < L, (run (compareAt b u) i).pos ∉ xs) :
    ∀ p ∈ xs, ∀ i < L, (run u i).board p = u.board p := by
  let v := compareAt b u
  have sync (i : Nat) (hi : i ≤ L) :
      (run u i).pos = (run v i).pos ∧ (run u i).dir = (run v i).dir ∧
      (∀ p, p ∉ xs → (run u i).board p = (run v i).board p) ∧
      (∀ p ∈ xs, (run u i).board p = u.board p) := by
    induction i with
    | zero =>
      refine ⟨rfl,rfl,fun p hp => ?_,fun _ _ => rfl⟩
      exact Classical.byContradiction (fun h => hp ((he p).mpr h))
    | succ i ih =>
      obtain ⟨hp,hd,hb,hx⟩ := ih (by omega)
      have hm : (run v i).pos ∉ xs := hv i hi
      have hr := hb _ hm
      rw [run_succ,run_succ]
      refine ⟨?_,?_,?_,?_⟩
      · simp only [step,hp,hd,hr]
      · simp only [step,hp,hd,hr]
      · intro q hq
        simp only [step,hp,flip,hb q hq]
      · intro q hq
        change flip (run u i).board (run u i).pos q = _
        rw [hp,flip_other _ (show q ≠ (run v i).pos from fun h => hm (h ▸ hq))]
        exact hx _ hq
  exact fun p hp i hi => (sync i (Nat.le_of_lt hi)).2.2.2 p hp

theorem delete_mark {u : State} {b : Board} {xs : List Point}
    (hd : xs.Nodup) (he : ∀ p, p ∈ xs ↔ u.board p ≠ b p)
    {p : Point} (hp : p ∈ xs) :
    ∀ q, q ∈ xs.erase p ↔ u.board q ≠ flip b p q := by
  intro q
  rw [hd.mem_erase_iff,he]
  by_cases h : q=p
  · subst q
    have hm := (he p).mp hp
    cases hu : u.board p <;> cases hb : b p <;> simp [flip,hu,hb] at hm ⊢
  · simp [h]

end LangtonsAnt.Hamming.Contact
