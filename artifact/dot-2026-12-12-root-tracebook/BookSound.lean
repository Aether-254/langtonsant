import BookInk

/-!
# Soundness of the discovery clock

At a known query we can advance even after the desired interval
ends. At the next unknown query the test bounds the elapsed time
for all sites charged up to then. If that query still belongs to
the interval, charge it and continue on the branch determined by
the actual board bit.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook
open Picket.Time (Covers)
open Mouth.Pocket.Ten (trace)

variable {s : State} {A F : List Point} {b : Bool} {k c r w : Nat} {t : Tape}

theorem tail (h : Covers s w A) : Covers (step s) (w-1) A := by
  intro i hi
  have ht := h (1+i) (by omega)
  rw [trace,run_add] at ht
  exact ht

theorem below (hc : Charged A k t) (hg : t.Good s) (ha : A.length≤18)
    (h : Covers s w A) (hl : ¬lit t=true) (hw : 0<w) : k<18 :=
  Nat.le_trans (hc.new hg hl (h 0 hw) false).bound ha

theorem sound (hs : scan r k c t=true)
    (hc : Charged A k t) (hg : t.Good s) (hi : Saved s A b F k c t)
    (ha : A.length≤18) (h : Covers s w A) (hr : r≤55) :
    55-r+w≤chart A.length F.length := by
  induction r generalizing t k c w s with
  | zero =>
    simp only [scan,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at hs
    obtain ⟨hl,hk,ht⟩ := hs
    have hw : ¬0<w := fun hw => Nat.ne_of_lt
      (below hc hg ha h (by rw [hl];decide) hw) hk
    have := payment hi hc ha
    omega
  | succ r ih =>
    rw [scan] at hs
    split at hs
    · rename_i hl
      rw [shade_eq hg hl] at hs
      have ht := ih hs (hc.keep _) hg.advance (hi.old hg) (tail h) (by omega)
      omega
    · rename_i hl
      simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hs
      by_cases hw : 0<w
      · have hk := below hc hg ha h hl hw
        obtain ⟨h₀,h₁⟩ := hs.2.resolve_left (Nat.ne_of_lt hk)
        have hf : scan r (k+1) (if s.board s.pos then c+1 else c)
            (t.advance (s.board s.pos))=true := by
          cases s.board s.pos
          · exact h₀
          · exact h₁
        have := ih hf (hc.new hg hl (h 0 hw) _) hg.advance (hi.fresh hg hl (h 0 hw))
          (tail h) (by omega)
        omega
      · have := Nat.le_trans hs.1 (payment hi hc ha)
        omega

theorem white (hc : Verified) (hg : Profile.white.Good s)
    (ho : O∈A) (hw : s.board O=false) (ha : A.length≤18)
    (hf : Sparse s A b F) (h : Covers s w A) :
    w≤chart A.length F.length := by
  have := sound hc (Charged.boot ho) hg (Saved.boot hf ho hw) ha h (Nat.le_refl _)
  omega

end LangtonsAnt.RangePower.Root.TraceBook
