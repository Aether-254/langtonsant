import RankedClocks

/-!
# A kernel-computable difference-bound matrix

A matrix entry is a lower bound on the difference of two normalized
clocks, biased by 16384. Each actual clock is in [-6000,6000], so
zero can always be used for an unknown bound. The closure is ordinary
Floyd--Warshall (max-plus), but each row is stored as one natural number
with 17-bit digits. One arithmetic and bitwise update relaxes a whole
row. The lemmas below prove this implementation correct in the kernel;
no machine integer, external calculation or overflow assumption is used.
-/

namespace LangtonsAnt.RankPorts

def Small (t : Int) : Prop := -6000 ≤ t ∧ t ≤ 6000

theorem Word104.clock_small (w : Word104) {i : Nat} (hi : i < 104) :
    Small (w.clock i) := by
  have hx (n : Nat) : -(n : Int) ≤ (wordPos w.read n).1 ∧ (wordPos w.read n).1 ≤ n := by
    induction n with
    | zero => exact ⟨Int.le_refl _, Int.le_refl _⟩
    | succ n ih =>
      change -((n+1 : Nat) : Int) ≤ (move (wordPos w.read n) (outDir w.read n)).1 ∧
        (move (wordPos w.read n) (outDir w.read n)).1 ≤ ((n+1 : Nat) : Int)
      cases outDir w.read n <;> simp [move] <;> omega
  have := hx i
  simp [Small, clock, Drift.stableTime, Drift.lift]
  omega

namespace Packed

/-- Repetend with `n` ones in base 2^17. -/
def ones : Nat → Nat
  | 0 => 0
  | n+1 => 1 + 131072 * ones n

def digit (r i : Nat) := (r >>> (17*i)) &&& 131071

def delta (u d : Nat) := d &&& (((d &&& (65536*u)) >>> 16) * 65535)

def advance (u a pivot r : Nat) :=
  let d := (49152+a)*u + pivot - r
  r + delta u d

/-- Every digit is below half of the guard bit and denotes
a valid biased lower bound on the column time minus the row time. -/
inductive Holds (t : Int) : List Int → Nat → Prop
  | nil : Holds t [] 0
  | cons {u : Int} {us : List Int} {x r : Nat}
      (bound : (x : Int) ≤ 16384 + u - t) (fits : x < 32768)
      (rest : Holds t us r) : Holds t (u :: us) (x + 131072*r)

private theorem split_and {x y : Nat} (hx : x < 131072) (hy : y < 131072) (xs ys : Nat) :
    ((x + 131072*xs) &&& (y + 131072*ys)) = (x &&& y) + 131072*(xs &&& ys) := by
  have h := Nat.mod_add_div ((x + 131072*xs) &&& (y + 131072*ys)) (2^17)
  rw [Nat.and_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at h
  rw [show 2^17 = 131072 by decide, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h
  rw [show (x + 131072*xs)/131072 = xs by omega,
    show (y + 131072*ys)/131072 = ys by omega] at h
  exact h.symm

private theorem guard {x : Nat} (hx : x < 131072) : (x &&& 65536) = x/65536*65536 := by
  have h := Nat.mod_add_div (x &&& 65536) (2^16)
  rw [Nat.and_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at h
  have ha : x/65536 &&& 1 = x/65536 := by
    rw [show 1 = 2^1-1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [show 2^16 = 65536 by decide, show 65536%65536 = 0 by decide, Nat.and_zero,
    show 65536/65536 = 1 by decide, ha] at h
  omega

private theorem delta_split {d : Nat} (hd : d < 131072) (u ds : Nat) :
    delta (1 + 131072*u) (d + 131072*ds) =
      (d - 65536) + 131072*delta u ds := by
  have hc : 65536 * (1 + 131072*u) = 65536 + 131072*(65536*u) := by omega
  unfold delta
  rw [hc, split_and hd (by decide), guard hd, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, show 2^16 = 65536 by decide]
  have hm (z : Nat) (hz : z % 65536 = 0) :
      ((d/65536*65536 + 131072*z) / 65536) * 65535 =
      (d/65536)*65535 + 131072*((z/65536)*65535) := by omega
  have hz : (ds &&& (65536*u)) % 65536 = 0 := by
    rw [show 65536 = 2^16 by decide, Nat.and_mod_two_pow,
      Nat.mul_mod_right, Nat.and_zero]
  rw [hm _ hz, split_and hd (by omega)]
  by_cases h : d < 65536
  · rw [show d/65536 = 0 by omega, Nat.zero_mul, Nat.and_zero]
    omega
  · rw [show d/65536 = 1 by omega, Nat.one_mul, show 65535 = 2^16-1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    omega

private theorem advance_split {x y a : Nat} (hx : x < 32768) (hy : y < 32768)
    (ha : a < 32768) (u p r : Nat) (hr : r ≤ 32768 * u) :
    advance (1 + 131072*u) a (y + 131072*p) (x + 131072*r) =
      (x + ((49152+a+y-x)-65536)) + 131072 * advance u a p r := by
  have hm : (49152+a)*(1+131072*u) = (49152+a) + 131072*((49152+a)*u) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (49152+a)]
  have hq : 32768*u ≤ (49152+a)*u := Nat.mul_le_mul_right u (by omega)
  have he : (49152+a)*(1+131072*u) + (y+131072*p) - (x+131072*r) =
      (49152+a+y-x) + 131072*((49152+a)*u + p-r) := by rw [hm]; omega
  unfold advance
  dsimp only
  rw [he, delta_split (by omega)]
  omega

theorem Holds.limit {t : Int} {ts : List Int} {r : Nat} (h : Holds t ts r) :
    r ≤ 32768 * ones ts.length := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons _ _ _ ih => rw [List.length_cons, ones]; omega

theorem Holds.adv {t q : Int} {ts : List Int} {r pivot a : Nat}
    (h : Holds t ts r) (hp : Holds q ts pivot)
    (ha : (a : Int) ≤ 16384 + q - t) (haf : a < 32768)
    (ht : Small t) (hs : ∀ u ∈ ts, Small u) :
    Holds t ts (advance (ones ts.length) a pivot r) := by
  induction h generalizing pivot with
  | nil =>
    cases hp
    simp [ones, advance, delta]
    exact .nil
  | @cons u us x r hx hf h ih =>
    cases hp with
    | @cons _ _ y p hy hfy hp =>
      have hu := hs u List.mem_cons_self
      rw [List.length_cons, ones, advance_split hf hfy haf _ _ _ h.limit]
      apply Holds.cons
      · omega
      · unfold Small at hu ht
        omega
      · exact ih hp (fun v hv => hs v (List.mem_cons_of_mem _ hv))

def pick : List α → Nat → α → α
  | [], _, a => a
  | x :: _, 0, _ => x
  | _ :: xs, i+1, a => pick xs i a

theorem pick_eq {xs : List α} {i : Nat} (h : i < xs.length) (d : α) :
    pick xs i d = xs[i] := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (by simpa using h)

theorem Holds.at_digit {t : Int} {ts : List Int} {r : Nat} (h : Holds t ts r)
    {i : Nat} (hi : i < ts.length) :
    (digit r i : Int) ≤ 16384 + ts[i] - t ∧ digit r i < 32768 := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons u us x r hx hf h ih =>
    cases i with
    | zero =>
      have he : digit (x+131072*r) 0 = x := by
        rw [digit, Nat.mul_zero, Nat.shiftRight_zero,
          show 131071 = 2^17-1 by decide, Nat.and_two_pow_sub_one_eq_mod]
        omega
      rw [he]
      exact ⟨hx, hf⟩
    | succ i =>
      have he : digit (x+131072*r) (i+1) = digit r i := by
        rw [digit, Nat.mul_succ, Nat.add_comm _ 17, Nat.shiftRight_add,
          Nat.shiftRight_eq_div_pow _ 17, show (x+131072*r)/2^17 = r by omega]
        rfl
      rw [he, List.getElem_cons_succ]
      exact ih _

abbrev Table := List Nat

def sweep (u k : Nat) (m : Table) : Table :=
  let pivot := pick m k 0
  m.map fun r => advance u (digit r k) pivot r

def loop (u : Nat) : Nat → Table → Table
  | 0, m => m
  | n+1, m => loop u n (sweep u n m)

def close (m : Table) : Table := loop (ones m.length) m.length m

def consistent (m : Table) : Bool :=
  (List.range m.length).all fun i => digit (pick m i 0) i ≤ 16384

structure Model (ts : List Int) (m : Table) : Prop where
  size : m.length = ts.length
  row : ∀ (i : Nat) (hi : i < ts.length), Holds ts[i] ts (pick m i 0)
  small : ∀ t ∈ ts, Small t

theorem Model.sweep_ok {ts : List Int} {m : Table} (h : Model ts m)
    {k : Nat} (hk : k < ts.length) : Model ts (sweep (ones ts.length) k m) := by
  refine ⟨by simp [sweep, h.size], ?_, h.small⟩
  intro i hi
  have hi' : i < m.length := h.size.symm ▸ hi
  have hr := h.row i hi
  obtain ⟨ha, hf⟩ := hr.at_digit hk
  rw [pick_eq hi'] at ha hf hr
  have hp := h.row k hk
  unfold sweep
  dsimp only
  rw [pick_eq (by simpa using hi' : i < (m.map _).length), List.getElem_map]
  exact hr.adv hp ha hf (h.small _ (List.getElem_mem hi)) h.small

theorem Model.closed {ts : List Int} {m : Table} (h : Model ts m) :
    Model ts (close m) := by
  rw [close, h.size]
  suffices ∀ n ≤ ts.length, ∀ t, Model ts t → Model ts (loop (ones ts.length) n t) from
    this ts.length (Nat.le_refl _) m h
  intro n
  induction n with
  | zero => exact fun _ _ hm => hm
  | succ n ih =>
    intro hn t hm
    exact ih (by omega) _ (hm.sweep_ok (by omega : n < ts.length))

theorem Model.consistent_eq {ts : List Int} {m : Table} (h : Model ts m) :
    consistent m = true := by
  rw [consistent, List.all_eq_true]
  intro i hi
  have hi : i < ts.length := by rw [← h.size]; exact List.mem_range.mp hi
  have hx := ((h.row i hi).at_digit hi).1
  apply decide_eq_true
  omega

end Packed
end LangtonsAnt.RankPorts
