import BandBudgets

/-! # Soundness of the bounded two-ended search -/

namespace LangtonsAnt.RankPorts.Band
open Packed

def Tracks (w : ShortWord) (s : Bool) (d : Nat) (c : Cursor) :=
  c.depth = d ∧ c.even = w.cost s d false ∧ c.oddCost = w.cost s d true ∧
    Models c.front (w.front s d)

theorem tracks_start (w : ShortWord) (s : Bool) : Tracks w s 0 start := by
  simp only [Tracks, start, w.cost_zero, w.front_zero]
  exact ⟨trivial,trivial,trivial,empty_models⟩

theorem Tracks.cap_cheap {w : ShortWord} {q : Query} {c : Cursor} {d : Nat}
    (h : Tracks w q.side d c) (hc : q.cheap = true) (hm : w.mass q.side (d+1) ≤ 21) :
    w.cross q.side d ≤ q.cap c := by
  obtain ⟨_, he, ho, _⟩ := h
  rw [ShortWord.mass_step, ShortWord.mass] at hm
  simp only [Query.cap, hc, ↓reduceIte, he, ho]
  omega

theorem Tracks.cap_long {w : ShortWord} {q : Query} {c : Cursor} {d : Nat}
    (h : Tracks w q.side d c) (hc : q.cheap = false) (hH : w.horizon = horizon)
    (hw : 14 ≤ w.span)
    (hd : d < 13) (hm : w.mass q.side 7 ≤ quota q.side) :
    w.cross q.side d ≤ q.cap c := by
  obtain ⟨h₀, he, ho, _⟩ := h
  have hs := w.mass_step q.side d
  have ht := w.mass_gap q.side (d := d+1) (n := w.span) (by omega) (by omega)
  have ht' := mass_total w hH q.side
  have ha := w.account_gap q.side (odd d) (d := d+1) (n := w.span) (by omega) (by omega)
  rw [w.cost_total, w.cost_step, ite_eq_left rfl] at ha
  have heq' := charge_eq w hH q.side (odd d)
  have hb : w.cross q.side d ≤
      (if odd d then account q.side true - w.cost q.side d true
        else account q.side false - w.cost q.side d false) - (13-d)/2 := by
    cases h' : odd d <;> rw [h'] at ha heq' <;> simp <;> omega
  simp only [Query.cap, hc, Bool.false_eq_true, ↓reduceIte, he, ho, h₀]
  have heq : w.cost q.side d false + w.cost q.side d true = w.mass q.side d := rfl
  simp only [heq]
  split
  · have h₆ := w.mass_gap q.side (d := d+1) (n := 7) (by omega) (by omega)
    omega
  · omega

/-- Every genuine strip with enough account follows a checked child. -/
theorem Tracks.follow {w : ShortWord} {q : Query} {c : Cursor} {d n : Nat}
    (h : Tracks w q.side d c) (hv : q.verify (n+1) c = true)
    (hH : w.horizon = horizon) (hw : 14 ≤ w.span) (hk : w.CutAway q.side)
    (hd : d < 13) (hcap : w.cross q.side d ≤ q.cap c)
    (hlong : q.cheap = false → Cover) :
    ∃ c', Tracks w q.side (d+1) c' ∧ q.verify n c' = true ∧
      (q.cheap = true → marked atlas q.side (d+1)
        (w.cost q.side (d+1) false) (w.cost q.side (d+1) true)
        (shape (w.front q.side (d+1))) = true) := by
  obtain ⟨h₀, he, ho, hf⟩ := h
  have hfc : Models c.front (ports true (w.strip q.side d)) := hf
  obtain ⟨a, ha, b, hb, ts, hm⟩ := proposals hfc
    (show Legal (odd c.depth) (w.strip q.side d) by rw [h₀]; exact w.strip_legal q.side d)
    (w.strip_small q.side d) (cap := q.cap c)
    (fun i => by rw [w.far_flow]; exact hcap)
  let j := c.charge a.length b.length
  have hc : j = w.cross q.side d := by
    have hz := hm.size_flow hfc
    rw [w.far_flow] at hz
    change a.length + b.length = flow c.front true + w.cross q.side d at hz
    unfold j Cursor.charge
    omega
  have he' : c.e j = w.cost q.side (d+1) false := by
    rw [Cursor.e, h₀, hc, he, ShortWord.cost_step]
    cases odd d <;> rfl
  have ho' : c.o j = w.cost q.side (d+1) true := by
    rw [Cursor.o, h₀, hc, ho, ShortWord.cost_step]
  have hu : q.allow c a.length b.length = true := by
    have hj : 0 < j := hc.symm ▸ w.cross_pos q.side (by omega : d < w.span)
    have hk' : j ≤ q.cap c := hc.symm ▸ hcap
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true hj, decide_eq_true hk'⟩, ?_⟩
    apply Bool.or_eq_true_iff.mpr
    cases hq : q.cheap
    · right
      have hat := hlong hq
      have hn : nextShape c.front a.length b.length (odd d) =
          shape (w.front q.side (d+1)) := by
        rw [w.front_step _ _ hw hk hd, shape_send]
        exact hm.next_shape hfc q.side (odd d)
      have hh := hat.partner_ok w hH hw q.side (show d+1 ≤ w.span by omega)
      rw [← he', ← ho', ← hn, ← h₀] at hh
      exact hh
    · exact .inl rfl
  have hs := hm.raw_ok.closed
  obtain ⟨hmarked, hnext⟩ := Query.take hv ha hb hu hs.consistent_eq
  let c' := q.advance c (a,b) (close (raw (two a b)))
  have he'' : c'.even = w.cost q.side (d+1) false := he'
  have ho'' : c'.oddCost = w.cost q.side (d+1) true := ho'
  have h₀' : c'.depth = d+1 := congrArg (· + 1) h₀
  have hu' : Models c'.front (w.front q.side (d+1)) := by
    rw [w.front_step _ _ hw hk hd, hH]
    have hr := horizon.push_ok hm hs q.side (odd c.depth)
    have ht : odd d = odd c.depth := congrArg odd h₀.symm
    rw [ht]
    exact hr
  exact ⟨c', ⟨h₀', he'', ho'', hu'⟩, hnext, fun hq => by
    rw [← he'', ← ho'', ← hu'.shape_eq, ← h₀']
    exact hmarked hq⟩

theorem cover_on_wall
    (hr : ∀ s, marked atlas s 0 0 0 (shape empty) = true)
    (ht : ∀ s, (Query.mk s true).verify 7 start = true)
    (w : ShortWord) (hH : w.horizon = horizon) (hw : 14 ≤ w.span)
    (s : Bool) (hk : w.CutAway s) (d : Nat) (hd : d ≤ w.span) (hm : w.mass s d ≤ 21) :
    d ≤ 6 ∧ marked atlas s d (w.cost s d false) (w.cost s d true) (shape (w.front s d)) = true := by
  let q := Query.mk s true
  suffices ∃ c, Tracks w s d c ∧ q.verify (7-d) c = true ∧
      marked atlas s d (w.cost s d false) (w.cost s d true) (shape (w.front s d)) = true by
    obtain ⟨_, _, hv, hx⟩ := this
    have := Query.accept hv
    exact ⟨by omega, hx⟩
  induction d with
  | zero =>
    refine ⟨start, tracks_start w s, ht s, ?_⟩
    rw [ShortWord.cost_zero, ShortWord.cost_zero, ShortWord.front_zero]
    exact hr s
  | succ d ih =>
    have hi : w.mass s d ≤ 21 := by rw [w.mass_step] at hm; omega
    obtain ⟨c, hc, hv, _⟩ := ih (by omega) hi
    have hf := Query.accept hv
    rw [show 7-d = (7-(d+1))+1 by omega] at hv
    have hb := Tracks.cap_cheap (q := q) hc rfl hm
    obtain ⟨n, hn, hnext, he⟩ := Tracks.follow (q := q) hc hv hH hw hk (by omega) hb
      (fun h => False.elim ((by decide : true ≠ false) h))
    exact ⟨n, hn, hnext, he rfl⟩

theorem verified_cover
    (hr : ∀ s, marked atlas s 0 0 0 (shape empty) = true)
    (ht : ∀ s, (Query.mk s true).verify 7 start = true) : Cover := by
  intro w hH hw s d hd hm
  obtain ⟨k, hk, hs⟩ := seam w s
  have h := cover_on_wall hr ht (recut w k hk) hH hw s hs d hd hm
  rw [shape_recut] at h
  exact h

theorem long_dead (ha : Cover) (ht : ∀ s, (Query.mk s false).verify 11 start = true)
    (w : ShortWord) (hH : w.horizon = horizon) (hw : 14 ≤ w.span)
    (s : Bool) (hk : w.CutAway s) (hm : w.mass s 7 ≤ quota s) : False := by
  let q := Query.mk s false
  have hrun (d : Nat) (hd : d ≤ 11) : ∃ c, Tracks w s d c ∧ q.verify (11-d) c = true := by
    induction d with
    | zero => exact ⟨start, tracks_start w s, ht s⟩
    | succ d ih =>
      obtain ⟨c, hc, hv⟩ := ih (by omega)
      rw [show 11-d = (11-(d+1))+1 by omega] at hv
      have hb := Tracks.cap_long (q := q) hc rfl hH hw (by omega) hm
      obtain ⟨n, hn, hnext, _⟩ := Tracks.follow (q := q) hc hv hH hw hk (by omega) hb
        (fun _ => ha)
      exact ⟨n, hn, hnext⟩
  obtain ⟨_, _, hv⟩ := hrun 11 (by decide)
  have := Query.accept hv
  omega

theorem verified_span (ha : Cover)
    (ht : ∀ s, (Query.mk s false).verify 11 start = true) (w : ShortWord)
    (hH : w.horizon = horizon) : w.span ≤ 13 := by
  by_cases hw : 14 ≤ w.span
  · obtain ⟨s, hm⟩ := short_side w hH hw
    obtain ⟨k, hk, hs⟩ := seam w s
    exact False.elim (long_dead ha ht (recut w k hk) hH hw s hs hm)
  · omega

end LangtonsAnt.RankPorts.Band
