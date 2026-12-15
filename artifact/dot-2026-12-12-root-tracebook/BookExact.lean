import BookReplay

/-!
# Sharpness and first-color obstructions

The chart concerns the start of the measured interval, not some
earlier launch. Its upper half only needs a bound on the initial
bits in the positions actually queried. Each given global black
budget admits a canonical finite witness with exactly m sites.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook
open Picket.Time (Covers seen_cover)
open Mouth.Pocket.Ten (rangeSize)

variable {s : State} {A F : List Point} {b : Bool} {m n M : Nat}

theorem exact_of (hc : Verified) (ht : Trials) (hm : m≤18) :
    (∃ s, InkAtMost s M ∧ rangeSize s n≤m) ↔ n≤chart m M := by
  constructor
  · rintro ⟨s,hi,ha⟩
    exact upper_ink hc hm hi ha
  · intro hn
    obtain ⟨s,_,hi,ha⟩ := lower ht hm hn
    exact ⟨s,hi,ha⟩

theorem free_of (hc : Verified) (ht : Trials) (hm : m≤18) :
    (∃ s, rangeSize s n ≤ m) ↔ n≤cap m := by
  constructor
  · rintro ⟨s,ha⟩
    exact range hc hm ha
  · intro hn
    obtain ⟨s,_,ha⟩ := (exact_of (M:=7) hc ht hm).mpr hn
    exact ⟨s,ha⟩

theorem ink_of (hc : Verified) (ht : Trials) (hm : m≤18) :
    (∃ s, InkAtMost s M ∧ rangeSize s (cap m)≤m) ↔ ink m≤M := by
  rw [exact_of hc ht hm,←ink_threshold hm]
  exact ⟨fun h => Nat.le_antisymm (bounded hm M) h,fun h => Nat.le_of_eq h.symm⟩

theorem local_ink (hc : Verified) (hm : m≤18)
    (ha : A.length≤m) (hf : Sparse s A b F) (h : Covers s (cap m) A) :
    ink m≤F.length := by
  apply (ink_threshold hm _).mp
  exact Nat.le_antisymm (bounded hm _) (upper hc hm ha (Nat.le_refl _) hf h)

theorem bits_of (hc : Verified) (hm : m≤18) (ha : rangeSize s (cap m)≤m) (b : Bool) :
    ink m≤((sites s (cap m)).filter (fun p => s.board p==b)).length :=
  local_ink hc hm ha (b:=b) (fun p hp he => List.mem_filter.mpr ⟨hp,by simp [he]⟩)
    (seen_cover _ _)

theorem strict {i j : Nat} (hi : i<j) (hj : j≤18) (M : Nat) :
    chart i M < chart j M := by
  have ht : ∀ p : Fin 18, ∀ q : Fin 8, chart p.val q.val < chart (p.val+1) q.val :=
    by decide
  apply Nat.lt_of_lt_of_le _ (rows hi hj M)
  rw [clipped i M,clipped (i+1) M]
  exact ht ⟨i,by omega⟩ ⟨_,by omega⟩

theorem full (hc : Verified) (hm : m≤18)
    (hi : InkAtMost s M) (ha : rangeSize s (chart m M)≤m) :
    rangeSize s (chart m M)=m := by
  apply Nat.le_antisymm ha
  apply Nat.le_of_not_lt
  intro hl
  have ht := upper_ink hc (Nat.le_trans ha hm) hi (Nat.le_refl _)
  exact Nat.not_lt_of_ge ht (strict hl hm M)

theorem attain (hc : Verified) (ht : Trials) (hm : m≤18) (M : Nat) :
    ∃ s, Canonical s ∧ InkAtMost s M ∧ rangeSize s (chart m M)=m := by
  obtain ⟨s,hs,hi,ha⟩ := lower ht hm (Nat.le_refl (chart m M))
  exact ⟨s,hs,hi,full hc hm hi ha⟩

theorem plateau_of (hc : Verified) (ht : ∃ F, test 19 8 62 F=true) :
    ∃ s, Canonical s ∧ InkAtMost s 8 ∧
      ∀ n, 56≤n → n≤62 → rangeSize s n=19 := by
  obtain ⟨F,hF⟩ := ht
  refine ⟨sample F,sample_canonical _,(test_sound hF (Nat.le_refl _)).1,?_⟩
  intro n hn hu
  apply Nat.le_antisymm (test_sound hF hu).2
  exact cost hc (m:=18) (Nat.le_refl _) (show 55<n from hn) _

end LangtonsAnt.RangePower.Root.TraceBook
