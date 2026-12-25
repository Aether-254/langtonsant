import WallWrite
/-
Erasing what was written on a wall.

`WallWrite` writes bits on a wall of the 12-square spiral with three flips for each set bit.  Here any of these bits are
erased, as late as we like, with four flips for each: these slots become clean wall again.  The flips are made in the
middle of a double lap, when the ant has just passed the wall.  Main result: `write_erase`.  If all set bits are erased,
then the turns of the ant are, from some time on, exactly those of the spiral that was never touched.
Core library only, no `native_decide`.
-/
set_option maxRecDepth 100000
set_option exponentiation.threshold 13000
namespace WallWrite
open Langton WallMemory

/-- states: 0 clean; 1 `V J J V V`; 2, 3, 4 lead from 0 to 1 (as 3, 4, 5 in `tab`); 5 (second half only), 6, 7 lead from 1 to 0 -/
def tabX : List (Half × Half) := [
  (⟨6, 0xccccc0fffff0ccccc0000000000000000000000000000000, 0x5e17a1e85e17a1e85e17a1e85e17a1e85e17a1e85e17a1e8, 192⟩,
   ⟨4, 0x333330fffff0333330000000000000000000000000000000, 0x5e17a1e85e17a1e85e17a1e85e17a1e85e17a1e85e17a1e8, 192⟩),
  (⟨7, 0xcf3cc0f3cff0c30cc05b68007ff8003cf000000000000000, 0x5e17a1e85e17a1e85e17a13cf285e17a13cf285e17a1e8, 184⟩,
   ⟨9, 0x30c330e79ff02493300c30000000005b68007ff8003cf000, 0x5e17a1e85e17a1e8586f085421e85a121e8586f085421e85a121e85e17a1e8, 248⟩),
  (⟨6, 0x1000cc4cc0fffff0cc4cc0000000000000000000000000000000, 0x5e17a1e85e17a1e85e17a1ea1785ef085e17a1e85e17a1e8, 192⟩,
   ⟨8, 0x600033c330fc7ff0301330006000004000000000000000000000, 0x5e17a1e85e17a1e8586f0852f085861a1ef7842f0859e6193cb285e17a1e85e17a1e8, 276⟩),
  (⟨9, 0xcf3cc0fccff0c90cc002e800071800072000040000024000, 0x5e17a1e85e17a1e85e17a13cf285e1210f5e10bc26196f0a1e85e17a1e8, 236⟩,
   ⟨6, 0x30c330ff9ff03c93301e30002d0000000000000000000000, 0x5e17a1e85e17a1e8586f085421e85a121e85ef085e17a1e85e17a1e8, 224⟩),
  (⟨5, 0xcf3cc0f3cff0c30cc0016800000000000000000000000000, 0x5e17a1e85e17a1e85e17a13cf285e17a13cf285e17a1e8, 184⟩,
   ⟨6, 0x30c330e79ff02493300c3000000000000000000000000000, 0x5e17a1e85e17a1e8586f085421e85a121e8586f085421e85a121e85e17a1e8, 248⟩),
  (⟨7, 0xcf3cc0f3cff0c30cc05b68007ff8003cf000000000000000, 0x5e17a1e85e17a1e85e17a13cf285e17a13cf285e17a1e8, 184⟩,
   ⟨9, 0x400000000030d330e78ff02693300c30000000005b68007ff8003cf000, 0x5e17a1e85e17a1e85e12150f421e93cf2f50bc26f085421e85a121e85e17a1e8, 256⟩),
  (⟨4, 0xcc4cc0f27ff0c4ccc0000000000000000000000000000000, 0x5e17a1e85e17a1e85e17a1e85e17af085e1285e17a1e8, 180⟩,
   ⟨6, 0x333330e4fff0313330180000040000000000000000000000, 0x5e17a1e85e17a1e85e17a1e85e121e85421e843d0a121e85e17a1e8, 220⟩),
  (⟨6, 0xccccc0fffff0ccccc05a00007f0000000000000000000000, 0x5e17a1e85e17a1e85e17a1e85e17a1e85e17a1e85e17a1e8, 192⟩,
   ⟨6, 0x333330fffff0333330000000000000000000000000000000, 0x5e17a1e85e17a1e85e17a1e85e17a1e85e17a1e85e17a1e8, 192⟩)]
def A0 (σ : Nat) : Half := (tabX.getD σ (dflt, dflt)).1
def A1 (σ : Nat) : Half := (tabX.getD σ (dflt, dflt)).2
def nxX (σ : Nat) : Nat := [0, 1, 3, 4, 1, 6, 7, 0].getD σ 0
theorem tabX_ok : ∀ σ < 8, okH 0 (A0 σ) (A1 (if σ = 5 then 1 else σ)) = true ∧ okH 2 (A1 σ) (A0 (nxX σ)) = true := by
  decide +kernel
/-- the four squares that erase a double joint, relative to the slot and to the second pass -/
def ers : List (Int × Int) := [(-7, -4), (-10, 0), (-12, -3), (-12, -2)]

/-! ## Half a double lap at a time, for any boards of the slots -/
structure Gd (N : Nat) (r k : Int) (H : Nat → Half) (z z' : State) : Prop where
  rl : Rl (DS N r) z'.black z z'
  win : Win N k H z'
/-- the untouched spiral after the first pass of double lap `m` over the slots -/
def Mz (N m : Nat) : State := run (pre m ++ reps (6 * N)).length (Z m)
theorem half_one {N : Nat} {r : Int} {m : Nat} {A B : Nat → Half} {z' : State} (h : Gd N r (2 * m) A (Z m) z')
    (hk : ∀ t < N, OkH 0 (A t) (B t)) (hm : 6 * N ≤ m) (hr : 27 ≤ r) (hr' : r ≤ 24 + 4 * m) :
    let w := pre m ++ cv (fun t => (A t).w) N
    foll w z' ∧ Gd N r (2 * m + 1) B (Mz N m) (run w.length z') := by
  have hf := (inv m).fol
  obtain ⟨q1, q2, q3, q4⟩ := (inv m).pos
  rw [lapW_split hm, WallMemory.foll_append, WallMemory.foll_append] at hf
  obtain ⟨f1, f2, _⟩ := hf
  have s0 : 0 = sx (2 * (m : Int)) := by rw [sx, odd, decide_eq_false (by omega)]; rfl
  obtain ⟨a1, r1, p1⟩ := h.rl.av f1 ⟨by rw [q1]; omega, by rw [q2]; omega, q3, q4⟩
    (av_mono (av_pre hm hr) fun a b => DS_sub)
  have w1 := h.win.keep r1 (fun t ht => by have := (hk t ht).d9; omega)
  obtain ⟨a2, r2, w2⟩ := pass_all s0 hk (by omega) (self r1) w1 ⟨by rw [p1.1]; omega, by rw [p1.2.1]; omega, p1.2.2⟩ f2
  refine ⟨(WallMemory.foll_append _ _ _).2 ⟨a1, a2⟩, ?_, ?_⟩
  · rw [Mz, List.length_append, List.length_append, run_add, run_add]; exact r2
  · rw [List.length_append, run_add]; exact w2
theorem half_two {N : Nat} {r : Int} {m : Nat} {B C : Nat → Half} {z' : State} (h : Gd N r (2 * m + 1) B (Mz N m) z')
    (hk : ∀ t < N, OkH 2 (B t) (C t)) (hC : ∀ t < N, (C t).dep ≤ 9) (hm : 6 * N ≤ m) (hr : 27 ≤ r) (hr' : r ≤ 24 + 4 * m) :
    let w := mid m (6 * N) ++ (cv (fun t => (B t).w) N ++ post m (6 * N))
    foll w z' ∧ Gd N r (2 * (m + 1 : Nat)) C (Z (m + 1)) (run w.length z') := by
  have hf := (inv m).fol
  obtain ⟨q1, q2, q3, q4⟩ := (inv m).pos
  rw [lapW_split hm, WallMemory.foll_append, WallMemory.foll_append, WallMemory.foll_append, WallMemory.foll_append] at hf
  obtain ⟨f1, f2, f3, f4, f5⟩ := hf
  have s1 : 2 = sx (2 * (m : Int) + 1) := by rw [sx, odd, decide_eq_true (by omega)]; rfl
  have p1 := (av_keep (av_pre hm hr) f1 ⟨by rw [q1]; omega, by rw [q2]; omega, q3, q4⟩).2
  have p2 := reps_end (6 * N) f2 p1
  have h1 := h.rl
  rw [Mz, List.length_append, run_add] at h1
  obtain ⟨a3, r3, p3⟩ := h1.av f3 p2 (av_mono (av_mid hm hr) fun a b => DS_sub)
  have w3 := h.win.keep r3 (fun t ht => by have := (hk t ht).d9; omega)
  obtain ⟨a4, r4, w4⟩ := pass_all s1 hk (by omega) (self r3) w3 ⟨by rw [p3.1]; omega, by rw [p3.2.1]; omega, p3.2.2⟩ f4
  have p4 := reps_end (6 * N) f4 p3
  obtain ⟨a5, r5, p5⟩ := r4.av f5 p4 (av_mono (av_post hm hr) fun a b => DS_sub)
  have w5 := w4.keep r5 (fun t ht => by have := hC t ht; omega)
  refine ⟨(WallMemory.foll_append _ _ _).2 ⟨a3, (WallMemory.foll_append _ _ _).2 ⟨a4, a5⟩⟩, ?_, ?_⟩
  · rw [Z_succ, lapW_split hm]
    simp only [List.length_append, run_add]
    exact self r5
  · simp only [List.length_append, run_add]
    rw [show 2 * ((m + 1 : Nat) : Int) = 2 * (m : Int) + 1 + 1 by omega]; exact w5
/-- flips `l t` in the slots, `H` before and `H'` after -/
def okG (l : List (Int × Int)) (H H' : Half) : Bool :=
  decide (H'.dep ≤ H.dep ∧ H'.dep ≤ 9 ∧ H.bits < 2 ^ 264 ∧ H'.bits < 2 ^ 264) &&
  l.all (fun p => inn p.1 && decide (-9 ≤ p.2 ∧ p.2 ≤ 0)) &&
  (List.range 20).all fun i => let x := -(i : Int) - 1
    (List.range 13).all fun j => let y := (j : Int) - 9
      decide (y < -(H'.dep : Int)) || H'.c x y == xor (H.c x y) (l.contains (x, y))
/-- `l t`, moved to its place on the board -/
def place (N : Nat) (k : Int) (l : Nat → List (Int × Int)) : List (Int × Int) :=
  (List.range N).flatMap fun t => (l t).map fun p => (p.1 - 5 - 24 * (t : Int), 33 + 2 * k + p.2)
theorem mem_place {N k l a b} : (a, b) ∈ place N k l ↔ ∃ t < N, (a + 5 + 24 * (t : Int), b - 33 - 2 * k) ∈ l t := by
  simp only [place, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨p, h1, h2⟩ := List.mem_map.1 h
    simp only [Prod.mk.injEq] at h2
    refine ⟨t, ht, ?_⟩
    rw [show a + 5 + 24 * (t : Int) = p.1 by omega, show b - 33 - 2 * k = p.2 by omega]; exact h1
  · rintro ⟨t, ht, h⟩
    refine ⟨t, ht, List.mem_map.2 ⟨_, h, ?_⟩⟩
    simp only [Prod.mk.injEq]; omega
theorem Gd.flips {N : Nat} {r k : Int} {H H' : Nat → Half} {z z' : State} (h : Gd N r k H z z') (hr : r + 9 ≤ 33 + 2 * k)
    {l : Nat → List (Int × Int)} (hl : ∀ t < N, okG (l t) (H t) (H' t) = true) :
    Gd N r k H' z (flip (place N k l) z') := by
  simp only [okG, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hl
  refine ⟨⟨h.rl.px, h.rl.py, h.rl.pdx, h.rl.pdy, fun a b hd => ?_, fun _ _ _ => rfl⟩, fun t ht x y hx hy => ?_⟩
  · have : (place N k l).contains (a, b) = false := by
      rw [← Bool.not_eq_true, List.contains_iff_mem, mem_place]
      rintro ⟨t, ht, h2⟩
      have := (hl t ht).1.2 _ h2
      exact hd ⟨⟨t, ht, this.1⟩, by have := this.2; omega⟩
    show xor (z'.black a b) _ = _
    rw [this, Bool.xor_false]; exact h.rl.off a b hd
  · show xor (z'.black _ _) _ = _
    have hx' := hx
    simp only [inn, decide_eq_true_eq] at hx'
    have hc : (place N k l).contains (x - 5 - 24 * (t : Int), 33 + 2 * k + y) = (l t).contains (x, y) := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, mem_place, List.contains_iff_mem]
      constructor
      · rintro ⟨i, hi, h2⟩
        have h3 := ((hl i hi).1.2 _ h2).1
        simp only [inn, decide_eq_true_eq] at h3
        have : i = t := by omega
        subst this
        rw [show x - 5 - 24 * (i : Int) + 5 + 24 * i = x by omega, show 33 + 2 * k + y - 33 - 2 * k = y by omega] at h2
        exact h2
      · intro h2
        refine ⟨t, ht, ?_⟩
        rw [show x - 5 - 24 * (t : Int) + 5 + 24 * t = x by omega, show 33 + 2 * k + y - 33 - 2 * k = y by omega]
        exact h2
    obtain ⟨⟨⟨h1, d9, b1, b2⟩, h2⟩, h3⟩ := hl t ht
    rw [hc, h.win t ht x y hx (by omega)]
    by_cases hy4 : y < 4
    · have h9 := h3 (-x - 1).toNat (List.mem_range.2 (by omega)) (y + 9).toNat (List.mem_range.2 (by omega))
      rw [show -(((-x - 1).toNat : Nat) : Int) - 1 = x by omega, show (((y + 9).toNat : Nat) : Int) - 9 = y by omega] at h9
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h9
      exact (h9.resolve_left (by omega)).symm
    · rw [c_high b1 (by omega) (by omega), c_high b2 (by omega) (by omega)]
      cases hm : (l t).contains (x, y) with
      | false => rfl
      | true => have := h2 _ (List.contains_iff_mem.1 hm); omega

/-! ## Whole double laps -/
def lapX (N : Nat) (st : Nat → Nat) (m : Nat) : List Bool :=
  (pre m ++ cv (fun t => (A0 (st t)).w) N) ++ (mid m (6 * N) ++ (cv (fun t => (A1 (st t)).w) N ++ post m (6 * N)))
theorem a_ok {σ : Nat} (h : σ < 8) (h5 : σ ≠ 5) : OkH 0 (A0 σ) (A1 σ) := by
  have := (tabX_ok σ h).1
  rw [ite_eq_right h5] at this; exact okH_spec this
theorem d_ok : ∀ σ < 8, (A0 σ).dep ≤ 9 := fun σ h => (okH_spec (tabX_ok σ h).1).d9
theorem nxX_ok : ∀ σ < 8, nxX σ < 8 ∧ nxX σ ≠ 5 := by decide
theorem lap_X {N : Nat} {r : Int} {m : Nat} {st : Nat → Nat} {z' : State} (hst : ∀ t < N, st t < 8 ∧ st t ≠ 5)
    (h : Gd N r (2 * m) (fun t => A0 (st t)) (Z m) z') (hm : 6 * N ≤ m) (hr : 27 ≤ r) (hr' : r ≤ 24 + 4 * m) :
    foll (lapX N st m) z' ∧
      Gd N r (2 * (m + 1 : Nat)) (fun t => A0 (nxX (st t))) (Z (m + 1)) (run (lapX N st m).length z') := by
  obtain ⟨a1, h1⟩ := half_one h (B := fun t => A1 (st t)) (fun t ht => a_ok (hst t ht).1 (hst t ht).2) hm hr hr'
  obtain ⟨a2, h2⟩ := half_two h1 (C := fun t => A0 (nxX (st t))) (fun t ht => okH_spec (tabX_ok _ (hst t ht).1).2)
    (fun t ht => d_ok _ (nxX_ok _ (hst t ht).1).1) hm hr hr'
  refine ⟨(WallMemory.foll_append _ _ _).2 ⟨a1, a2⟩, ?_⟩
  rw [lapX, List.length_append, run_add]; exact h2
/-- states and times when nothing is flipped, from double lap `m` on -/
def stX (st : Nat → Nat) : Nat → Nat → Nat
  | 0 => st
  | j + 1 => fun t => nxX (stX st j t)
def tX (N : Nat) (st : Nat → Nat) (m : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => tX N st m j + (lapX N (stX st j) (m + j)).length
theorem laps_X {N : Nat} {r : Int} {m : Nat} {st : Nat → Nat} {z' : State} (hst : ∀ t < N, st t < 8 ∧ st t ≠ 5)
    (h : Gd N r (2 * m) (fun t => A0 (st t)) (Z m) z') (hm : 6 * N ≤ m) (hr : 27 ≤ r) (hr' : r ≤ 24 + 4 * m) : ∀ j,
    (∀ t < N, stX st j t < 8 ∧ stX st j t ≠ 5) ∧
    Gd N r (2 * (m + j : Nat)) (fun t => A0 (stX st j t)) (Z (m + j)) (run (tX N st m j) z')
  | 0 => ⟨hst, h⟩
  | j + 1 => by
    obtain ⟨h1, h2⟩ := laps_X hst h hm hr hr' j
    refine ⟨fun t ht => nxX_ok _ (h1 t ht).1, ?_⟩
    rw [tX, run_add]
    exact (lap_X h1 h2 (by omega) hr (by omega)).2
theorem laps_foll {N : Nat} {r : Int} {m : Nat} {st : Nat → Nat} {z' : State} (hst : ∀ t < N, st t < 8 ∧ st t ≠ 5)
    (h : Gd N r (2 * m) (fun t => A0 (st t)) (Z m) z') (hm : 6 * N ≤ m) (hr : 27 ≤ r) (hr' : r ≤ 24 + 4 * m) (j) :
    foll (lapX N (stX st j) (m + j)) (run (tX N st m j) z') := by
  obtain ⟨h1, h2⟩ := laps_X hst h hm hr hr' j
  exact (lap_X h1 h2 (by omega) hr (by omega)).1
theorem lapX_head (N st m) : ∃ rest, lapX N st m = reps (6 + m) ++ (w70 ++ rest) := by
  refine ⟨(reps (4 + m) ++ w1) ++ (reps 2 ++ (cv (fun t => (A0 (st t)).w) N ++ (mid m (6 * N) ++
    (cv (fun t => (A1 (st t)).w) N ++ post m (6 * N))))), ?_⟩
  simp only [lapX, pre, lA, List.flatMap_cons, List.flatMap_nil, segW, List.append_assoc, List.nil_append]
theorem lapX_pos (N st m) : 0 < (lapX N st m).length := by
  obtain ⟨rest, h⟩ := lapX_head N st m
  rw [h, List.length_append, reps_length]; omega
theorem tX_step (N st m j) : tX N st m j < tX N st m (j + 1) := by
  have := lapX_pos N (stX st j) (m + j); rw [tX]; omega
theorem tX_ge (N st m) : ∀ j, j ≤ tX N st m j
  | 0 => Nat.zero_le _
  | j + 1 => by have := tX_ge N st m j; have := tX_step N st m j; omega
theorem laps_never {N : Nat} {r : Int} {m : Nat} {st : Nat → Nat} {z' : State} (hst : ∀ t < N, st t < 8 ∧ st t ≠ 5)
    (h : Gd N r (2 * m) (fun t => A0 (st t)) (Z m) z') (hm : 6 * N ≤ m) (hr : 27 ≤ r) (hr' : r ≤ 24 + 4 * m)
    (P : Nat) (hP : 0 < P) : ¬ ∃ M, ∀ t, M ≤ t → turnOf z' (t + P) = turnOf z' t := by
  apply not_periodic _ P hP
  intro M
  obtain ⟨rest, he⟩ := lapX_head N (stX st M) (m + M)
  refine ⟨tX N st m M, 6 + (m + M), rest, tX_ge _ _ _ _, by omega, fun i hi => ?_⟩
  simp only [← he] at hi ⊢
  rw [turnOf, run_add]; exact Langton.foll_get _ _ (laps_foll hst h hm hr hr' M) i hi

/-- with clean slots the laps are those of the untouched spiral -/
theorem lapX_clean {N m : Nat} (hm : 6 * N ≤ m) {st : Nat → Nat} (h : ∀ t < N, st t = 0) : lapX N st m = lapW m := by
  have e : (A0 0).w = reps 6 ∧ (A1 0).w = reps 6 := by decide +kernel
  have e0 : cv (fun t => (A0 (st t)).w) N = reps (6 * N) := by
    rw [← cv_reps]; exact cv_congr fun t ht => by rw [h t ht]; exact e.1
  have e1 : cv (fun t => (A1 (st t)).w) N = reps (6 * N) := by
    rw [← cv_reps]; exact cv_congr fun t ht => by rw [h t ht]; exact e.2
  rw [lapX, e0, e1, lapW_split hm]
  simp only [List.append_assoc]
theorem stX_clean {N : Nat} {st : Nat → Nat} (h : ∀ t < N, st t = 0) : ∀ j, ∀ t < N, stX st j t = 0
  | 0, t, ht => h t ht
  | j + 1, t, ht => by show nxX (stX st j t) = 0; rw [stX_clean h j t ht]; rfl
/-- ... and so are all turns -/
theorem same_turns {N : Nat} {r : Int} {m : Nat} {st : Nat → Nat} {z' : State} (hst : ∀ t < N, st t = 0)
    (h : Gd N r (2 * m) (fun t => A0 (st t)) (Z m) z') (hm : 6 * N ≤ m) (hr : 27 ≤ r) (hr' : r ≤ 24 + 4 * m) (n : Nat) :
    turnOf z' n = turn (tm m + n) := by
  have ht : ∀ j, tm m + tX N st m j = tm (m + j) := by
    intro j; induction j with
    | zero => rfl
    | succ j ih => rw [tX, ← Nat.add_assoc, ih, lapX_clean (by omega) (stX_clean hst j)]; rfl
  have key : ∀ j, n < tX N st m j → turnOf z' n = turn (tm m + n) := by
    intro j
    induction j with
    | zero => intro g; exact absurd g (Nat.not_lt_zero _)
    | succ j ih =>
      intro g
      by_cases g' : n < tX N st m j
      · exact ih g'
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt g')
        have hf := laps_foll (fun t ht => by rw [hst t ht]; decide) h hm hr hr' j
        rw [lapX_clean (by omega) (stX_clean hst j)] at hf
        have hi : i < (lapW (m + j)).length := by
          rw [tX, lapX_clean (by omega) (stX_clean hst j)] at g; omega
        rw [turnOf, run_add, ← Nat.add_assoc, ht, turn_lap _ _ hi]
        exact Langton.foll_get _ _ hf i hi
  exact key (n + 1) (by have := tX_ge N st m (n + 1); omega)

/-! ## Write, wait, erase -/
theorem ok_write : okG (mv 0) (A0 0) (A0 2) = true ∧ okG [] (A0 0) (A0 0) = true := by decide +kernel
theorem ok_erase : okG ers (A1 1) (A1 5) = true ∧ okG [] (A1 1) (A1 1) = true ∧ okG [] (A1 0) (A1 0) = true := by
  decide +kernel
/-- slot states after the writing -/
def sW (b : Nat → Bool) (t : Nat) : Nat := if b t then 2 else 0
/-- the squares that erase slot `t` (of `N`) when the ant has just passed the wall in double lap `J + 3` after the writing -/
def cells4 (N J t : Nat) : List (Int × Int) := ers.map fun p =>
  (p.1 - 5 - 24 * (t : Int), 33 + 2 * (2 * ((Q N + (J + 3) : Nat) : Int) + 1) + p.2)
theorem stW (b t) : ∀ J, stX (sW b) (J + 3) t = if b t then 1 else 0
  | 0 => by simp only [stX, sW]; cases b t <;> rfl
  | J + 1 => by show nxX (stX (sW b) (J + 3) t) = _; rw [stW b t J]; cases b t <;> rfl
theorem start_gd {N : Nat} (hN : 1 ≤ N) (b : Nat → Bool) :
    Gd N (24 + 4 * (Q N : Nat)) (2 * (Q N : Nat)) (fun t => A0 (sW b t)) (Z (Q N)) (flip (pattern N b) (run (writeTime N) start)) := by
  have h := good_start hN (m := Q N) (by rw [Q]; omega)
  have e : H0 0 = A0 0 := rfl
  have h1 : Gd N (24 + 4 * (Q N : Nat)) (2 * (Q N : Nat)) (fun _ => A0 0) (Z (Q N)) (Z (Q N)) := ⟨h.rl, h.win⟩
  have h2 := h1.flips (H' := fun t => A0 (sW b t)) (l := fun t => if b t then mv 0 else []) (by omega) (fun t _ => by
    simp only [sW]; cases b t
    · exact ok_write.2
    · exact ok_write.1)
  have : place N (2 * (Q N : Nat)) (fun t => if b t then mv 0 else []) = pattern N b := by
    rw [place, pattern]
    apply flatMap_congr'
    intro t _
    cases b t with
    | false => rfl
    | true =>
      simp only [ite_true, cells3, mv, List.getD_cons_zero, List.map_cons, List.map_nil, Q, List.cons.injEq,
        Prod.mk.injEq, and_true]
      omega
  rw [this] at h2; exact h2

/-- **Write, keep, erase.**  Take the run of the 12-square spiral, `N ≥ 1`, and any waiting time of `J` double laps.
Write ANY string `b` as in `write_once`: at step `writeTime N` flip the three squares `cells3 N t` of the set bits.
There is a later time `E ≥ J` such that for ANY set `e` of bits to be erased: flip at time `E` the four squares
`cells4 N J t` of the set bits `t` with `e t`.  Then
1. the turns never become periodic (no highway);
2. at every later lap time `τ j` the square `(-17 - 24 t, 70 + 24 N + 4 J + 4 j)` shows (white = 1) bit `t` of `b` without `e`;
3. if all set bits are erased, the turns are from some time on exactly those of the untouched 12-square spiral. -/
theorem write_erase (N : Nat) (hN : 1 ≤ N) (J : Nat) (b : Nat → Bool) :
    ∃ E : Nat, J ≤ E ∧ ∀ e : Nat → Bool,
      let s := flip ((List.range N).flatMap fun t => if b t && e t then cells4 N J t else [])
        (run E (flip (pattern N b) (run (writeTime N) start)))
      (∀ P, 0 < P → ¬ ∃ M, ∀ t, M ≤ t → turnOf s (t + P) = turnOf s t) ∧
      (∃ τ : Nat → Nat, (∀ j, τ j < τ (j + 1)) ∧ ∀ j t, t < N →
        (run (τ j) s).black (-17 - 24 * (t : Int)) (70 + 24 * (N : Int) + 4 * (J : Int) + 4 * (j : Int)) = !(b t && !e t)) ∧
      ((∀ t < N, b t = true → e t = true) → ∃ n1 n2, ∀ n, turnOf s (n1 + n) = turn (n2 + n)) := by
  have hQ : 6 * N + 4 = Q N := rfl
  have h0 := start_gd hN b
  have hst : ∀ t < N, sW b t < 8 ∧ sW b t ≠ 5 := fun t _ => by simp only [sW]; cases b t <;> decide
  obtain ⟨h1, h2⟩ := laps_X hst h0 (by omega) (by omega) (by omega) (J + 3)
  simp only [stW] at h2
  have hu : ∀ c : Bool, (if c then 1 else 0) < 8 ∧ (if c then 1 else 0) ≠ 5 := by decide
  have h3 := (half_one h2 (B := fun t => A1 (if b t then 1 else 0)) (fun t _ => a_ok (hu _).1 (hu _).2)
    (by omega) (by omega) (by omega)).2
  rw [← run_add] at h3
  generalize (pre (Q N + (J + 3)) ++ cv (fun t => (A0 (if b t then 1 else 0)).w) N).length = d at h3
  refine ⟨tX N (sW b) (Q N) (J + 3) + d, by have := tX_ge N (sW b) (Q N) (J + 3); omega, fun e => ?_⟩
  let σ : Nat → Nat := fun t => if b t then (if e t then 5 else 1) else 0
  have h4 := h3.flips (H' := fun t => A1 (σ t)) (l := fun t => if b t && e t then ers else []) (by omega) (fun t _ => by
    simp only [σ]; cases b t <;> cases e t
    · exact ok_erase.2.2
    · exact ok_erase.2.2
    · exact ok_erase.2.1
    · exact ok_erase.1)
  have hp : place N (2 * ((Q N + (J + 3) : Nat) : Int) + 1) (fun t => if b t && e t then ers else [])
      = (List.range N).flatMap fun t => if b t && e t then cells4 N J t else [] := by
    rw [place]; apply flatMap_congr'
    intro t _
    cases b t && e t <;> rfl
  rw [hp] at h4
  have hσ : ∀ t, σ t < 8 := fun t => by simp only [σ]; cases b t <;> cases e t <;> decide
  have h5 := (half_two h4 (C := fun t => A0 (nxX (σ t))) (fun t _ => okH_spec (tabX_ok _ (hσ t)).2)
    (fun t _ => d_ok _ (nxX_ok _ (hσ t)).1) (by omega) (by omega) (by omega)).2
  generalize List.length (mid _ _ ++ _) = d2 at h5
  intro s
  have hn : ∀ t < N, nxX (σ t) < 8 ∧ nxX (σ t) ≠ 5 := fun t _ => nxX_ok _ (hσ t)
  have late : ∀ j t, stX (fun t => nxX (σ t)) (j + 2) t = if b t && !e t then 1 else 0 := by
    intro j t; induction j with
    | zero => simp only [stX, σ]; cases b t <;> cases e t <;> rfl
    | succ j ih => show nxX (stX (fun t => nxX (σ t)) (j + 2) t) = _; rw [ih]; cases b t && !e t <;> rfl
  have L := laps_X hn h5 (by omega) (by omega) (by omega)
  refine ⟨fun P hP => ?_, ⟨fun j => d2 + tX N (fun t => nxX (σ t)) (Q N + (J + 3) + 1) (j + 2), fun j => ?_, fun j t ht => ?_⟩, fun hall => ?_⟩
  · have h6 := laps_never hn h5 (by omega) (by omega) (by omega) P hP
    rintro ⟨M, h7⟩
    apply h6
    refine ⟨M, fun t ht => ?_⟩
    simp only [turnOf, ← run_add]
    rw [← Nat.add_assoc]; exact h7 _ (by omega)
  · exact Nat.add_lt_add_left (tX_step _ _ _ _) _
  · have h6 := (L (j + 2)).2.win t ht (-12) (-3) (by decide)
      (by simp only [late]; have : ∀ c : Bool, 3 ≤ (A0 (if c then 1 else 0)).dep := by decide
          have := this (b t && !e t); omega)
    have ec : ∀ c : Bool, (A0 (if c then 1 else 0)).c (-12) (-3) = !c := by decide +kernel
    simp only [late, ec, ← run_add] at h6
    rw [← h6]; congr 1 <;> omega
  · have clean : ∀ t < N, stX (fun t => nxX (σ t)) 2 t = 0 := by
      intro t ht
      rw [late 0 t]
      cases hb : b t with
      | false => rfl
      | true => rw [hall t ht hb]; rfl
    have h7 := same_turns clean (L 2).2 (by omega) (by omega) (by omega)
    refine ⟨d2 + tX N (fun t => nxX (σ t)) (Q N + (J + 3) + 1) 2, tm (Q N + (J + 3) + 1 + 2), fun n => ?_⟩
    rw [← h7 n]; simp only [turnOf, ← run_add]; rfl

end WallWrite
