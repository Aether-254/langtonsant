import VaultProof

/-!
# Seven simultaneous Triad.lower bounds and a checked chart

Any offending upper prefix is a single Triad.target. Earlier states must
therefore still be extendible to that Triad.target. A two-step Triad.lower bound
plus unit charges suffices for every Triad.target at distance at least two.
-/
namespace LangtonsAnt.RankPorts.Vault
open Triad (Rail)

namespace Word
variable (w : Word)

theorem tick_total (s : Bool) (n : Nat) : (w.ticket s n).total = w.mass s n := rfl

theorem bad_cap {a : Triad.Chart} {n : Nat}
    (h : (w.ticket true n).good a n ≠ true) : w.mass true n ≤ Triad.target n := by
  by_cases hc : w.mass true n ≤ Triad.cutoff n
  · exact Nat.le_trans hc (Nat.le_max_left _ _)
  have hs : Triad.cutoff n < w.cost true n false + w.cost true n true := Nat.lt_of_not_ge hc
  have hl : ¬ Triad.lower n ≤ w.mass true n := by
    intro hh
    apply h
    rw [Triad.Mark.good, w.tick_total]
    simp [hh,Triad.allMarked,ticket,hs]
  unfold Triad.target
  omega

private theorem upper_step {a : Triad.Chart} {n : Nat} {c : Triad.Cursor}
    (hw : w.Trimmed) (heq : n=w.depth) (hk : w.Canonical true) (hf : Fits w true c)
    (hn : n ≤ 7) (hd : c.d < n) (hb : (w.ticket true n).good a n ≠ true) :
    w.cross true c.d ≤ (Triad.Query.mk a true).cap c ∧
    Fits.Goal ⟨a,true⟩ (c.d+1) (w.ticket true (c.d+1)) = true := by
  have hw' := w.depth_le
  have h₁ := w.bad_cap hb
  have h₂ := Triad.target_bound n hn
  have h₃ := w.mass_gap true (show c.d+1 ≤ n by omega) (by omega)
  constructor
  · rw [w.mass_step] at h₃
    simp only [Triad.Query.cap,↓reduceIte,hf.spent]
    omega
  · simp only [Fits.Goal,↓reduceIte,Bool.or_eq_true,Bool.not_eq_true']
    by_cases he : c.d+1 = n
    · left
      rw [he]
      exact Bool.eq_false_iff.mpr hb
    right
    simp only [Triad.Mark.later, tick_total, Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true]
    refine ⟨by omega,?_⟩
    have hy := w.need hw hk.1 (c.d+1) n (by omega) (by omega)
    change w.mass true (c.d+1) + Triad.reserve (n-(c.d+1)) (odd (c.d+1))
      (w.ticket true (c.d+1)).sig ≤ _ at hy
    by_cases he' : n=c.d+1+1
    · right
      rw [show n-(c.d+1) = 1 by omega] at hy
      rw [← he']
      change w.mass true (c.d+1) + Triad.first (odd (c.d+1)) (w.ticket true (c.d+1)).sig ≤ _ at hy
      exact decide_eq_true (Nat.le_trans hy h₁)
    · left
      have h₄ : 7-(c.d+1) ≠ 0 := by omega
      have h₅ : 7-(c.d+1) ≠ 1 := by omega
      have h₆ : n-(c.d+1) ≠ 0 := by omega
      have h₇ : n-(c.d+1) ≠ 1 := by omega
      simp only [Triad.reserve,h₄,h₅,h₆,h₇,↓reduceIte] at hy ⊢
      apply decide_eq_true
      omega

theorem top_good {a : Triad.Chart} {n fuel : Nat} {c : Triad.Cursor}
    (hw : w.Trimmed) (heq : n=w.depth) (hk : w.Canonical true) (hn : n ≤ 7) (hd : c.d < n)
    (hf : Fits w true c) (hv : (Triad.Query.mk a true).verify fuel c = true) :
    (w.ticket true n).good a n = true := by
  induction fuel generalizing c with
  | zero => contradiction
  | succ fuel ih =>
    by_cases ht : (w.ticket true n).good a n = true
    · exact ht
    obtain ⟨hc,hg⟩ := w.upper_step hw heq hk hf hn hd ht
    obtain ⟨hgood,hnext⟩ := Fits.step hf hw hk (by omega) hv hc hg
    by_cases he : n = c.d+1
    · rw [he]
      exact hgood rfl
    · obtain ⟨b,hb,hfb,hvb⟩ := hnext (by omega)
      exact ih (by omega : b.d < n) hfb hvb

end Word


/-- A top prefix of any period obeys the archived chart. No time
hypothesis is required: a violating prefix would itself be affordable. -/
theorem cover_of_scan {a : Triad.Chart} (h : (Triad.Query.mk a true).verify 7 Triad.start = true)
    (w : Word) (hs : true = w.side) {n : Nat} (heq : n = w.depth) (hn : 0 < n) (hn' : n ≤ 7) :
    Triad.lower n ≤ w.mass true n ∧ (w.mass true n ≤ Triad.cutoff n →
      Triad.marked a n (w.cost true n false) (w.cost true n true) (Triad.shape (w.front true n)) = true) := by
  obtain ⟨r,hc⟩ := w.canonical hs
  let v := w.orient r
  have ht : (v.ticket true n).good a n = true := by
    by_cases hu : (v.ticket true n).good a n = true
    · exact hu
    have hc' := Nat.le_trans (v.bad_cap hu) (Triad.target_bound n hn')
    have hv : v.Trimmed := by
      apply v.trimmed_of_mass (by change 0 < w.depth;omega) (by change w.depth ≤ 8;omega)
      rw [← hc.1,← show n = v.depth from heq]
      exact hc'
    exact v.top_good hv heq hc hn' (show Triad.start.d < n from hn) (fits_start v true) h
  rw [Triad.Mark.good,Bool.and_eq_true,decide_eq_true_eq] at ht
  refine ⟨ht.1,?_⟩
  intro hm
  let z : Rail := match r with
    | .red => .red
    | .blue => .gold
    | .gold => .blue
  have hr := Triad.allMarked.ok ht.2 (show (v.ticket true n).e + (v.ticket true n).o ≤ Triad.cutoff n from hm) z
  have he : Triad.rotate z (v.ticket true n).sig = Triad.shape (w.front true n) := by
    simp only [v,Word.ticket,w.orient_shape]
    cases r <;> rfl
  rw [he] at hr
  exact hr


theorem cover (w : Word) (hs : true = w.side) {n : Nat} (heq : n = w.depth)
    (hn : 0 < n) (hn' : n ≤ 7) :
    Triad.lower n ≤ w.mass true n ∧ (w.mass true n ≤ Triad.cutoff n →
      Triad.marked Triad.chart n (w.cost true n false) (w.cost true n true) (Triad.shape (w.front true n)) = true) :=
  cover_of_scan (Triad.Work.accept Triad.top_checked) w hs heq hn hn'

end LangtonsAnt.RankPorts.Vault
