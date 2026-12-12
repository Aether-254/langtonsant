import RankedExplore

/-! # Search soundness for the two-sided scans -/

namespace LangtonsAnt.RankPorts
open Packed

namespace Word104

variable (w : Word104)

def mass (s : Bool) (d : Nat) := w.cost s d false + w.cost s d true

theorem mass_step (s : Bool) (d : Nat) :
    w.mass s (d+1) = w.mass s d + w.cross s d := by
  unfold mass
  rw [cost_step, cost_step]
  cases odd d <;> simp <;> omega

theorem mass_total (s : Bool) : w.mass s w.span = 52 := by
  rw [mass, cost_total, cost_total]
  cases s <;> rfl

theorem mass_gap (s : Bool) {d n : Nat} (hd : d ≤ n) (hn : n ≤ w.span) :
    w.mass s d + (n-d) ≤ w.mass s n := by
  induction n with
  | zero => rw [show d = 0 by omega]; omega
  | succ n ih =>
    by_cases h : d = n+1
    · rw [h]; omega
    have hx := ih (by omega) (by omega)
    have hp := w.cross_pos s (d := n) (by omega)
    rw [mass_step]
    omega

theorem account_gap (s p : Bool) {d n : Nat} (hd : d ≤ n) (hn : n ≤ w.span) :
    w.cost s d p + (n-d)/2 ≤ w.cost s n p := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : n = d
    · rw [he]; omega
    by_cases hf : n = d+1
    · rw [hf, cost_step]; omega
    obtain ⟨k, rfl⟩ : ∃ k, n = k+1+1 := ⟨n-2, by omega⟩
    have hx := ih k (by omega) (by omega) (by omega)
    have h₁ := w.cross_pos s (d := k) (by omega)
    have h₂ := w.cross_pos s (d := k+1) (by omega)
    have ho : odd (k+1) = !(odd k) := by
      by_cases h : k%2 = 1
      · simp [odd, h, show (k+1)%2 ≠ 1 by omega]
      · simp [odd, h, show (k+1)%2 = 1 by omega]
    rw [cost_step, cost_step, ho]
    cases odd k <;> cases p <;> simp <;> omega

theorem short_side (hw : 14 ≤ w.span) : ∃ s, w.mass s 7 ≤ threshold s := by
  have he := w.cost_split true (d := 7) (n := w.span-7) (by omega) true
  have ho := w.cost_split true (d := 7) (n := w.span-7) (by omega) false
  have hx := w.mass_gap false (d := 7) (n := w.span-7) (by omega) (by omega)
  simp [budget, mass] at he ho hx
  by_cases h : w.mass true 7 ≤ 25
  · exact ⟨true, h⟩
  · refine ⟨false, ?_⟩
    simp [mass, threshold] at h ⊢
    omega

end Word104

def Tracks (w : Word104) (s : Bool) (d : Nat) (c : Cursor) :=
  c.depth = d ∧ c.even = w.cost s d false ∧ c.oddCost = w.cost s d true ∧
    Models c.front (w.front s d)

theorem tracks_start (w : Word104) (s : Bool) : Tracks w s 0 start := by
  simp only [Tracks, start, w.cost_zero, w.front_zero]
  exact ⟨trivial,trivial,trivial,empty_models⟩

theorem Tracks.cap_cheap {w : Word104} {q : Scan} {c : Cursor} {d : Nat}
    (h : Tracks w q.side d c) (hc : q.cheap = true) (hm : w.mass q.side (d+1) ≤ 21) :
    w.cross q.side d ≤ q.cap c := by
  obtain ⟨_, he, ho, _⟩ := h
  rw [Word104.mass_step, Word104.mass] at hm
  simp only [Scan.cap, hc, ↓reduceIte, he, ho]
  omega

theorem Tracks.cap_long {w : Word104} {q : Scan} {c : Cursor} {d : Nat}
    (h : Tracks w q.side d c) (hc : q.cheap = false) (hw : 14 ≤ w.span)
    (hd : d < 14) (hm : w.mass q.side 7 ≤ threshold q.side) :
    w.cross q.side d ≤ q.cap c := by
  obtain ⟨h₀, he, ho, _⟩ := h
  have hs := w.mass_step q.side d
  have ht := w.mass_gap q.side (d := d+1) (n := w.span) (by omega) (by omega)
  rw [w.mass_total] at ht
  have ha := w.account_gap q.side (odd d) (d := d+1) (n := w.span) (by omega) (by omega)
  rw [w.cost_total, w.cost_step, ite_eq_left rfl] at ha
  have hb : w.cross q.side d ≤
      (if odd d then budget q.side true - w.cost q.side d true
        else budget q.side false - w.cost q.side d false) - (13-d)/2 := by
    cases h' : odd d <;> rw [h'] at ha <;> simp <;> omega
  simp only [Scan.cap, hc, Bool.false_eq_true, ↓reduceIte, he, ho, h₀]
  have heq : w.cost q.side d false + w.cost q.side d true = w.mass q.side d := rfl
  simp only [heq]
  split
  · have h₆ := w.mass_gap q.side (d := d+1) (n := 7) (by omega) (by omega)
    omega
  · omega

/-- Every genuine strip with enough budget follows a checked child. -/
theorem Tracks.follow {w : Word104} {q : Scan} {c : Cursor} {d n : Nat}
    (h : Tracks w q.side d c) (hv : q.verify (n+1) c = true)
    (hd : d < w.span) (hcap : w.cross q.side d ≤ q.cap c)
    (hlong : q.cheap = false → cover q.atlas ∧ 14 ≤ w.span) :
    ∃ c', Tracks w q.side (d+1) c' ∧ q.verify n c' = true ∧
      (q.cheap = true → marked q.atlas q.side (d+1)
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
    rw [Cursor.e, h₀, hc, he, Word104.cost_step]
    cases odd d <;> rfl
  have ho' : c.o j = w.cost q.side (d+1) true := by
    rw [Cursor.o, h₀, hc, ho, Word104.cost_step]
  have hu : q.allow c a.length b.length = true := by
    have hj : 0 < j := hc.symm ▸ w.cross_pos q.side hd
    have hk : j ≤ q.cap c := hc.symm ▸ hcap
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true hj, decide_eq_true hk⟩, ?_⟩
    apply Bool.or_eq_true_iff.mpr
    cases hq : q.cheap
    · right
      obtain ⟨hat, hw⟩ := hlong hq
      have hn : nextShape c.front a.length b.length (odd d) =
          shape (w.front q.side (d+1)) := by
        rw [Word104.front_step]
        exact hm.next_shape hfc q.side (odd d)
      have hh := hat.partner_ok w hw q.side (show d+1 ≤ w.span by omega)
      rw [← he', ← ho', ← hn, ← h₀] at hh
      exact hh
    · exact .inl rfl
  have hs := hm.raw_ok.closed
  obtain ⟨hmarked, hnext⟩ := Scan.take hv ha hb hu hs.consistent_eq
  let c' := q.advance c (a,b) (close (raw (two a b)))
  have he'' : c'.even = w.cost q.side (d+1) false := he'
  have ho'' : c'.oddCost = w.cost q.side (d+1) true := ho'
  have h₀' : c'.depth = d+1 := congrArg (· + 1) h₀
  have hu' : Models c'.front (w.front q.side (d+1)) := by
    rw [Word104.front_step]
    have hr := hm.project_ok hs q.side (odd c.depth)
    have ht : odd d = odd c.depth := congrArg odd h₀.symm
    rw [ht]
    exact hr
  exact ⟨c', ⟨h₀', he'', ho'', hu'⟩, hnext, fun hq => by
    rw [← he'', ← ho'', ← hu'.shape_eq, ← h₀']
    exact hmarked hq⟩

theorem verified_cover {a : Atlas}
    (hr : ∀ s, marked a s 0 0 0 (shape empty) = true)
    (ht : ∀ s, (Scan.mk a s true).verify 7 start = true) : cover a := by
  intro w s d hd hm
  let q := Scan.mk a s true
  suffices ∃ c, Tracks w s d c ∧ q.verify (7-d) c = true ∧
      marked a s d (w.cost s d false) (w.cost s d true) (shape (w.front s d)) = true by
    obtain ⟨_, _, hv, hx⟩ := this
    have := Scan.accept hv
    exact ⟨by omega, hx⟩
  induction d with
  | zero =>
    refine ⟨start, tracks_start w s, ht s, ?_⟩
    rw [Word104.cost_zero, Word104.cost_zero, Word104.front_zero]
    exact hr s
  | succ d ih =>
    change w.mass s (d+1) ≤ 21 at hm
    have hi : w.mass s d ≤ 21 := by rw [w.mass_step] at hm; omega
    obtain ⟨c, hc, hv, _⟩ := ih (by omega) hi
    have hf := Scan.accept hv
    rw [show 7-d = (7-(d+1))+1 by omega] at hv
    have hb := Tracks.cap_cheap (q := q) hc rfl hm
    obtain ⟨n, hn, hnext, he⟩ := Tracks.follow (q := q) hc hv hd hb (by intro h; contradiction)
    exact ⟨n, hn, hnext, he rfl⟩

theorem verified_span {a : Atlas} (ha : cover a)
    (ht : ∀ s, (Scan.mk a s false).verify 14 start = true) (w : Word104) :
    w.span ≤ 13 := by
  by_cases hw : 14 ≤ w.span
  · obtain ⟨s, hm⟩ := w.short_side hw
    let q := Scan.mk a s false
    have hrun (d : Nat) (hd : d ≤ 14) : ∃ c, Tracks w s d c ∧ q.verify (14-d) c = true := by
      induction d with
      | zero => exact ⟨start, tracks_start w s, ht s⟩
      | succ d ih =>
        obtain ⟨c, hc, hv⟩ := ih (by omega)
        rw [show 14-d = (14-(d+1))+1 by omega] at hv
        have hb := Tracks.cap_long (q := q) hc rfl hw hd hm
        obtain ⟨n, hn, hnext, _⟩ := Tracks.follow (q := q) hc hv (by omega) hb
          (fun _ => ⟨ha, hw⟩)
        exact ⟨n, hn, hnext⟩
    obtain ⟨_, _, hv⟩ := hrun 14 (by decide)
    have := Scan.accept hv
    omega
  · omega

end LangtonsAnt.RankPorts
