import PaddedMass

/-! # Combining two disjoint seven-cut projections -/
namespace LangtonsAnt.RankPorts.Seven
open Packed

def Bad (w : ShortWord) (s : Bool) : Prop :=
  w.mass s 7 ≤ low s ∨ (w.mass s 7 ≤ high s ∧ w.cost s 7 s ≤ weak s)

def Tracks (w : ShortWord) (s : Bool) (d : Nat) (c : Cursor) :=
  c.depth = d ∧ c.even = w.cost s d false ∧ c.oddCost = w.cost s d true ∧
    Models c.front (w.front s d)

theorem cap_bad {w : ShortWord} {s : Bool} {d : Nat} {c : Cursor}
    (hb : Bad w s) (hw : 14 ≤ w.span) (hd : d < 7) (ht : Tracks w s d c) :
    w.cross s d ≤ cap s c := by
  obtain ⟨hc,he,ho,_⟩ := ht
  have hs := w.mass_gap s (d := d+1) (n := 7) (by omega) (by omega)
  rw [w.mass_step] at hs
  have heq : (if s then c.oddCost else c.even) = w.cost s d s := by
    rw [he,ho]
    cases s <;> rfl
  have hm : c.even + c.oddCost = w.mass s d := by rw [he,ho]; rfl
  simp only [cap, hc, heq, hm, beq_iff_eq]
  rcases hb with h|⟨ha,hb⟩
  · omega
  have hp := w.gap_pair s (d := d+1) (by omega) hw
  rw [w.cost_step] at hp
  have hi : odd (d+1) = !(odd d) := by
    by_cases hh : d%2=1
    · simp [odd, hh, show (d+1)%2 ≠ 1 by omega]
    · simp [odd, hh, show (d+1)%2 = 1 by omega]
  rw [hi] at hp
  by_cases h : odd d = s
  · simp [h] at hp ⊢
    omega
  · have h' : (!odd d) = s := by cases e : odd d <;> cases s <;> simp_all
    rw [ite_eq_right h, ite_eq_left h'] at hp
    simp only [h, ↓reduceIte]
    split <;> omega

theorem exclude {w : ShortWord} {s : Bool} (hw : 14 ≤ w.span)
    (hH : w.horizon = Horizon.base) (hk : w.CutAway s) (hc : verify s 7 start = true) : ¬ Bad w s := by
  intro hb
  have run (d : Nat) (hd : d ≤ 7) : ∃ c, Tracks w s d c ∧ verify s (7-d) c = true := by
    induction d with
    | zero =>
      refine ⟨start, ?_, hc⟩
      simp only [Tracks, start, w.cost_zero, w.front_zero]
      exact ⟨trivial,trivial,trivial,empty_models⟩
    | succ d ih =>
      obtain ⟨c,ht,hv⟩ := ih (by omega)
      rw [show 7-d = (7-(d+1))+1 by omega] at hv
      have hcap := cap_bad hb hw hd ht
      obtain ⟨h₀,he,ho,hf⟩ := ht
      have hfc : Models c.front (ports true (w.strip s d)) := hf
      obtain ⟨a, ha, b, hbr, ts, hm⟩ := proposals hfc
        (show Legal (odd c.depth) (w.strip s d) by rw [h₀]; exact w.strip_legal s d)
        (w.strip_small s d) (cap := cap s c)
        (fun i => by rw [w.far_flow]; exact hcap)
      let j := c.charge a.length b.length
      have hj : j = w.cross s d := by
        have hz := hm.size_flow hfc
        rw [w.far_flow] at hz
        change a.length + b.length = flow c.front true + w.cross s d at hz
        unfold j Cursor.charge
        omega
      have he' : c.e j = w.cost s (d+1) false := by
        rw [Cursor.e, h₀, hj, he, ShortWord.cost_step]
        cases odd d <;> rfl
      have ho' : c.o j = w.cost s (d+1) true := by
        rw [Cursor.o, h₀, hj, ho, ShortWord.cost_step]
      have ht := hm.raw_ok.closed
      have hn := follow hv ha hbr (show 0 < j by rw [hj]; exact w.cross_pos s (by omega))
        (show j ≤ cap s c by rw [hj]; exact hcap) ht.consistent_eq
      refine ⟨_, ⟨congrArg (· + 1) h₀, he', ho', ?_⟩, hn⟩
      rw [w.front_step s d hw hk (by omega), hH, Horizon.send_base,
        show odd d = odd c.depth from congrArg odd h₀.symm]
      exact hm.project_ok ht s (odd c.depth)
  obtain ⟨_,_,hz⟩ := run 7 (by decide)
  contradiction

theorem combined (hs : ∀ s, verify s 7 start = true)
    (w : ShortWord) (hH : w.horizon = Horizon.base) (hp : w.P ≤ 100) : w.span ≤ 13 := by
  by_cases hw : 14 ≤ w.span
  · obtain ⟨i, hi, ht⟩ := exists_botLayer_phase (w := w.read) w.pos
    obtain ⟨j, hj, hb⟩ := exists_topLayer_phase (w := w.read) w.pos
    have ha : ¬ Bad w true := exclude (w := {w with cut := i, cut_lt := hi}) hw hH
      (by change layer (wordPos w.read i) = w.layerAt false 0; simp [ShortWord.layerAt, ht])
      (hs true)
    have hz : ¬ Bad w false := exclude (w := {w with cut := j, cut_lt := hj}) hw hH
      (by change layer (wordPos w.read j) = w.layerAt true 0; simp [ShortWord.layerAt, hb])
      (hs false)
    have he := w.joint hw hp
    simp only [Bad, weak, high, low, Bool.false_eq_true, ↓reduceIte] at ha hz
    omega
  · omega

end LangtonsAnt.RankPorts.Seven
