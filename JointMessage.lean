import JointMessageCheckZ
import JointMessageCheckW
import JointMessageCheckE
import JointMessageCompare
import JointMessageNext
import HighwayCounterexample
/-
Finite starts that carry a message of any length, which the ant reads while its spiral grows.

For every list `ks` of natural numbers there is a finite start (`start ks`, `start_finite`) whose L-shaped spiral has
`ks.length + 1` pairs of joints in one wall; the distances between neighbouring pairs are `64 + 8 k` for `k` in `ks`.
The run consists of blocks of laps (`all_blocks`) of three kinds (`Ph`):

* `eat`, 32 laps on which the concave corner uses up one pair of joints;
* `wait`, 4 laps of a regular spiral, with joints left in the wall;
* `tail`, 4 laps of a regular spiral, with no joints left.

The kinds come in the order `eat`, `k₁` times `wait`, `eat`, `k₂` times `wait`, ..., `eat`, and then `tail` for ever
(`kinds`). So the message can be read off from the run. The sequence of turns is not eventually periodic
(`never_periodic`), and the ant never enters a highway (`no_highway`). `JointChain` is the case where all `k` are 0.
The message of every start is finite: this is irregularity for as long as we like, not for ever.
Core library only, no `native_decide`.
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace JointMessage
open Langton hiding bd Rel bd_out
open JointChain

/-! ## The three blocks -/
theorem stdE : Std BE.F := ⟨⟨by decide, by decide, by decide, by decide, .inl rfl⟩, rfl, rfl, rfl⟩
theorem stdW : Std BW.F := ⟨⟨by decide, by decide, by decide, by decide, .inl rfl⟩, rfl, rfl, rfl⟩
theorem stdZ : Std BZ.F := ⟨⟨by decide, by decide, by decide, by decide, .inl rfl⟩, rfl, rfl, rfl⟩
theorem upsE : Ups BE.F BE.all 84 154 := .of (by decide +kernel)
theorem upsW : Ups BW.F BW.all 28 96 := .of (by decide +kernel)
theorem upsZ : Ups BZ.F BZ.all 28 110 := .of (by decide +kernel)
theorem uuE : ups BE.all = uu 8 := by decide +kernel
theorem uuW : ups BW.all = uu 1 := by decide +kernel
theorem uuZ : ups BZ.all = uu 1 := by decide +kernel

theorem outX {F : Fam} (h : Std F) {K0 : Par} {s : Int} (hs : (K0.a1 = 16 ∧ K0.a2 = 8 ∧ s = 64) ∨ (K0.a1 = 2 ∧ K0.a2 = 1 ∧ s = 8))
    (a : Int) (ha : ¬ (-248 ≤ a ∧ a < 168)) : ¬ (-184 ≤ GX F K0 (a + s) ∧ GX F K0 (a + s) < 104) := by
  simp only [GX, h.x1, h.x2]
  rcases hs with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ <;> rw [h1, h2] <;> unfold g <;> (repeat' split) <;> omega
theorem outEE (b : Int) (hb : ¬ (-208 ≤ b ∧ b < 464)) : ¬ (-144 ≤ g 156 4 16 b ∧ g 156 4 16 b < 336) ∧
    ¬ (-144 ≤ GY BE.F KE (b + 64) ∧ GY BE.F KE (b + 64) < 336) := by
  simp only [GY, BE.F, KE, g_zero]; constructor <;> unfold g <;> (repeat' split) <;> omega
theorem outEW (b : Int) (hb : ¬ (-208 ≤ b ∧ b < 464)) : ¬ (-144 ≤ id b ∧ id b < 336) ∧
    ¬ (-144 ≤ GY BW.F KE (b + 64) ∧ GY BW.F KE (b + 64) < 336) := by
  simp only [GY, BW.F, KE, g_zero, id]; constructor
  · omega
  · unfold g; (repeat' split) <;> omega
theorem outWE (b : Int) (hb : ¬ (-208 ≤ b ∧ b < 464)) : ¬ (-144 ≤ g 92 4 18 b ∧ g 92 4 18 b < 336) ∧
    ¬ (-144 ≤ GY BE.F KW (b + 8) ∧ GY BE.F KW (b + 8) < 336) := by
  simp only [GY, BE.F, KW, g_zero]; constructor <;> unfold g <;> (repeat' split) <;> omega
theorem outWW (b : Int) (hb : ¬ (-208 ≤ b ∧ b < 464)) : ¬ (-144 ≤ g 92 4 2 b ∧ g 92 4 2 b < 336) ∧
    ¬ (-144 ≤ GY BW.F KW (b + 8) ∧ GY BW.F KW (b + 8) < 336) := by
  simp only [GY, BW.F, KW, g_zero]; constructor <;> unfold g <;> (repeat' split) <;> omega
theorem outEZ (b : Int) (hb : ¬ (-208 ≤ b ∧ b < 464)) : ¬ (-144 ≤ id b ∧ id b < 336) ∧
    ¬ (-144 ≤ GY BZ.F KA (b + 64) ∧ GY BZ.F KA (b + 64) < 336) := by
  simp only [GY, BZ.F, KA, g_zero, id]; constructor
  · omega
  · unfold g; (repeat' split) <;> omega
theorem outZZ (b : Int) (hb : ¬ (-208 ≤ b ∧ b < 464)) : ¬ (-144 ≤ g 112 4 2 b ∧ g 112 4 2 b < 336) ∧
    ¬ (-144 ≤ GY BZ.F KZ (b + 8) ∧ GY BZ.F KZ (b + 8) < 336) := by
  simp only [GY, BZ.F, KZ, g_zero]; constructor <;> unfold g <;> (repeat' split) <;> omega
theorem g_le {c p : Int} (hp : P3 p) (k : Nat) (y : Int) : g c p k y ≤ y := by
  unfold g; rcases hp with rfl | rfl | rfl <;> (repeat' split) <;> omega

/-! ## Configurations -/
/-- the kinds of blocks -/
inductive Ph where
  | eat | wait | tail
deriving DecidableEq, Repr
/-- the kind of the next block, the rows of the pairs left over, the inserted periods, the position of the corner -/
structure Cf where
  ph : Ph
  rs : List Int
  K : Par
  o : Int
def Cf.next : Cf → Cf
  | ⟨.eat, [], K, o⟩ => ⟨.tail, [], ⟨K.a1 + 16, K.a2 + 8, K.b1 + 32, K.b3 + 16, 0⟩, o - 64⟩
  | ⟨.eat, r :: rs, K, o⟩ => if r = 86 then ⟨.eat, rs.map (· - 64), ⟨K.a1 + 16, K.a2 + 8, K.b1 + 32, K.b2 - 16, K.b3 + 16⟩, o - 64⟩
      else ⟨.wait, (r :: rs).map (· - 64), ⟨K.a1 + 16, K.a2 + 8, K.b1 + 32, K.b2, K.b3 + 16⟩, o - 64⟩
  | ⟨.wait, r :: rs, K, o⟩ => if r = 30 then ⟨.eat, rs.map (· - 8), ⟨K.a1 + 2, K.a2 + 1, K.b1 + 4, K.b2 - 18, K.b3 + 2⟩, o - 8⟩
      else ⟨.wait, (r :: rs).map (· - 8), ⟨K.a1 + 2, K.a2 + 1, K.b1 + 4, K.b2 - 2, K.b3 + 2⟩, o - 8⟩
  | ⟨_, _, K, o⟩ => ⟨.tail, [], ⟨K.a1 + 2, K.a2 + 1, K.b1 + 4, K.b2, 0⟩, o - 8⟩
/-- the turns of the next block -/
def Cf.word (c : Cf) : List Bool := match c.ph with
  | .eat => turns BE.F BE.all c.K c.rs
  | .wait => turns BW.F BW.all c.K c.rs
  | .tail => turns BZ.F BZ.all c.K c.rs

/-- the board at the beginning of a block -/
def Ok : Cf → State → Prop
  | ⟨.eat, rs, K, o⟩, t => Last (22 + 4 * K.b2) 22 rs ∧ Rp CN BE.F BE.D BE.N0 K rs o o t
  | ⟨.wait, rs, K, o⟩, t => (∃ r rest, rs = r :: rest ∧ Last (4 * K.b2 - 42) (-34) rs) ∧ Rp CN BW.F BW.D BW.N0 K rs o o t
  | ⟨.tail, rs, K, o⟩, t => rs = [] ∧ K.b3 = 0 ∧ 2 ≤ K.b2 ∧ Rp CN BZ.F BZ.D BZ.N0 K rs o o t

theorem Last.shift {s : Int} (hs : s % 8 = 0) : ∀ {rs : List Int} {p hi : Int}, Last hi p rs → Last (hi - s) (p - s) (rs.map (· - s))
  | [], _, _, h => by show _ = _; have h : _ = _ := h; omega
  | r :: rs, p, hi, h => by
    have h1 := h.1; have h2 := h.2.1
    exact ⟨show p - s + 64 ≤ r - s by omega, show (r - s) % 8 = 6 by omega, Last.shift hs h.2.2⟩
theorem Last.cast {hi hi' p p' : Int} {rs : List Int} (h : Last hi p rs) (e : hi = hi') (e' : p = p') : Last hi' p' rs := by subst e; subst e'; exact h
/-- the lower bound matters for the first pair only -/
theorem Last.low {hi p p' r : Int} {rs : List Int} (h : Last hi p (r :: rs)) (e : p' + 64 ≤ r) : Last hi p' (r :: rs) := ⟨e, h.2⟩

theorem Ok.next : ∀ {c : Cf} {t : State}, Ok c t → foll c.word t ∧ Ok c.next (run c.word.length t)
  | ⟨.eat, [], K, o⟩, t, ⟨h1, h⟩ => by
    have h1 : 22 + 4 * (K.b2 : Int) = 22 := h1
    have := Rp.next (r0 := 0) (s := 64) (m := 8) (K0 := KA) (K' := ⟨K.a1 + 16, K.a2 + 8, K.b1 + 32, K.b3 + 16, 0⟩) (rest := []) (ly := id) stdE stdZ rfl rfl (by decide) (by decide)
      BE.good upsE uuE pat (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl
      (fun b => by
        obtain ⟨δ, d1, d2, -⟩ := hY64 (F := BE.F) (F' := BZ.F) (K := K) (K' := ⟨K.a1 + 16, K.a2 + 8, K.b1 + 32, K.b3 + 16, 0⟩) (B := K.b3) (c := 112) (hp := false) (by decide)
          (fun b => by simp only [GY, BE.F, show K.b2 = 0 by omega, g_zero]; rfl) (fun b => by simp only [GY, BZ.F, g_zero])
          (fun b => by simp only [GY, BZ.F, JointChain.KB, g_zero]) (fun h => by cases h) b
        refine ⟨δ, d1, d2.trans ?_⟩
        simp only [GY, KA, JointChain.KB])
      (.inl ⟨rfl, cmp0_spec cEZ (outX stdZ (.inl ⟨rfl, rfl, rfl⟩)) outEZ (fun b => Int.le_refl _)⟩)
      (⟨22, 22, by decide, by omega, rfl⟩) h
    exact ⟨this.1, rfl, rfl, by show 2 ≤ K.b3 + 16; omega, this.2⟩
  | ⟨.eat, r :: rs, K, o⟩, t, ⟨h1, h⟩ => by
    have l1 := h1.1; have l2 := h1.2.1; have l3 := h1.2.2.le
    by_cases hr : r = 86
    · subst hr
      have := Rp.next (r0 := 86) (s := 64) (m := 8) (K0 := KE) (K' := ⟨K.a1 + 16, K.a2 + 8, K.b1 + 32, K.b2 - 16, K.b3 + 16⟩) (rest := rs) stdE stdE rfl rfl (by decide) (by decide)
        BE.good upsE uuE pat (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl
        (hYs (p := 16) (q := 16) (B := K.b2 - 16) stdE stdE rfl rfl rfl (.inr rfl) (by decide) (by decide) (by decide) (by decide) rfl (by omega) rfl rfl rfl rfl rfl)
        (.inr ⟨rfl, rfl, by decide, ent, cmpM_spec cEE (outX stdE (.inl ⟨rfl, rfl, rfl⟩)) outEE⟩)
        (⟨22, _, by decide, by omega, h1⟩) h
      rw [Cf.next, ite_eq_left rfl]
      exact ⟨this.1, (h1.2.2.shift (s := 64) (by decide)).cast (by simp only []; omega) (by decide), this.2⟩
    · have := Rp.next (r0 := 0) (s := 64) (m := 8) (K0 := KE) (K' := ⟨K.a1 + 16, K.a2 + 8, K.b1 + 32, K.b2, K.b3 + 16⟩) (rest := r :: rs) stdE stdW rfl rfl (by decide) (by decide)
        BE.good upsE uuE pat (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl
        (fun b => by
          have := hYs (p := 0) (q := 16) (B := K.b2) (K := K) (K' := ⟨K.a1 + 16, K.a2 + 8, K.b1 + 32, K.b2, K.b3 + 16⟩) (K0 := KE) stdE stdW rfl rfl rfl (.inr rfl) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl b
          simp only [g_zero] at this; exact this)
        (.inl ⟨rfl, cmp0_spec cEW (outX stdW (.inl ⟨rfl, rfl, rfl⟩)) outEW (fun b => Int.le_refl _)⟩)
        (⟨22, _, by decide, by omega, h1⟩) h
      rw [Cf.next, ite_eq_right hr]
      refine ⟨this.1, ⟨_, _, rfl, ?_⟩, this.2⟩
      exact ((h1.low (p' := 30) (by omega)).shift (s := 64) (by decide)).cast (by simp only []; omega) (by decide)
  | ⟨.wait, [], K, o⟩, t, ⟨h1, h⟩ => by obtain ⟨r, rest, h1, -⟩ := h1; cases h1
  | ⟨.wait, r :: rs, K, o⟩, t, ⟨h1, h⟩ => by
    obtain ⟨_, _, -, h1⟩ := h1
    have l1 := h1.1; have l2 := h1.2.1; have l3 := h1.2.2.le
    by_cases hr : r = 30
    · subst hr
      have := Rp.next (r0 := 30) (s := 8) (m := 1) (K0 := KW) (K' := ⟨K.a1 + 2, K.a2 + 1, K.b1 + 4, K.b2 - 18, K.b3 + 2⟩) (rest := rs) stdW stdE rfl rfl (by decide) (by decide)
        BW.good upsW uuW pat (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl
        (hYs (p := 18) (q := 2) (B := K.b2 - 18) stdW stdE rfl rfl rfl (.inl rfl) (by decide) (by decide) (by decide) (by decide) rfl (by omega) rfl rfl rfl rfl rfl)
        (.inr ⟨rfl, rfl, by decide, ent, cmpM_spec cWE (outX stdE (.inr ⟨rfl, rfl, rfl⟩)) outWE⟩)
        (⟨-34, _, by decide, by omega, h1⟩) h
      rw [Cf.next, ite_eq_left rfl]
      exact ⟨this.1, (h1.2.2.shift (s := 8) (by decide)).cast (by simp only []; omega) (by decide), this.2⟩
    · have := Rp.next (r0 := 0) (s := 8) (m := 1) (K0 := KW) (K' := ⟨K.a1 + 2, K.a2 + 1, K.b1 + 4, K.b2 - 2, K.b3 + 2⟩) (rest := r :: rs) stdW stdW rfl rfl (by decide) (by decide)
        BW.good upsW uuW pat (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl
        (hYs (p := 2) (q := 2) (B := K.b2 - 2) stdW stdW rfl rfl rfl (.inl rfl) (by decide) (by decide) (by decide) (by decide) rfl (by omega) rfl rfl rfl rfl rfl)
        (.inl ⟨rfl, cmp0_spec cWW (outX stdW (.inr ⟨rfl, rfl, rfl⟩)) outWW (g_le p4 _)⟩)
        (⟨-34, _, by decide, by omega, h1⟩) h
      rw [Cf.next, ite_eq_right hr]
      refine ⟨this.1, ⟨_, _, rfl, ?_⟩, this.2⟩
      exact ((h1.low (p' := -26) (by omega)).shift (s := 8) (by decide)).cast (by simp only []; omega) (by decide)
  | ⟨.tail, rs, K, o⟩, t, ⟨h1, h2, h3, h⟩ => by
    subst h1
    have := Rp.next (r0 := 0) (s := 8) (m := 1) (K0 := KZ) (K' := ⟨K.a1 + 2, K.a2 + 1, K.b1 + 4, K.b2, 0⟩) (rest := []) stdZ stdZ rfl rfl (by decide) (by decide)
      BZ.good upsZ uuZ pat (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl
      (hYz (B := K.b2 - 2) stdZ rfl rfl rfl (by omega) (by simp only []; omega) h2 rfl rfl rfl rfl)
      (.inl ⟨rfl, cmp0_spec cZZ (outX stdZ (.inr ⟨rfl, rfl, rfl⟩)) outZZ (g_le p4 _)⟩)
      (⟨62, 62, by decide, by omega, rfl⟩) h
    exact ⟨this.1, rfl, rfl, h3, this.2⟩

/-! ## The starts and their runs -/
/-- rows of the pairs after the one in row `p`: the distances are `64 + 8 k` -/
def rows : Int → List Nat → List Int
  | _, [] => []
  | p, k :: ks => (p + 64 + 8 * k) :: rows (p + 64 + 8 * k) ks
/-- periods of clean wall that make room for these pairs -/
def pad : List Nat → Nat
  | [] => 0
  | k :: ks => 16 + 2 * k + pad ks
def first (ks : List Nat) : Cf := ⟨.eat, rows 22 ks, ⟨0, 0, 0, pad ks, 0⟩, 0⟩
/-- the start with the message `ks`; the ant is at `(24, 0)` and faces north -/
def start (ks : List Nat) : State where
  black a b := match (rows 22 ks).find? fun r => decide (Win r b) with
    | some r => if -77 ≤ a then Cb CN a (b - r) || Ex (a - r) (b - r) else bd BE.N0 a (GY BE.F (first ks).K b)
    | none => bd BE.N0 a (GY BE.F (first ks).K b)
  x := 24
  y := 0
  dx := 0
  dy := 1

theorem rows_last : ∀ (ks : List Nat) (p : Int), p % 8 = 6 → Last (p + 4 * pad ks) p (rows p ks)
  | [], p, _ => by show _ = _; simp only [pad]; omega
  | k :: ks, p, h => ⟨by omega, by omega, (rows_last ks (p + 64 + 8 * k) (by omega)).cast (by simp only [pad]; omega) rfl⟩
theorem rows_shift (s : Int) : ∀ (ks : List Nat) (p : Int), (rows p ks).map (· - s) = rows (p - s) ks
  | [], _ => rfl
  | k :: ks, p => by
    have e : p + 64 + 8 * (k : Int) - s = p - s + 64 + 8 * k := by omega
    rw [rows, rows, List.map_cons, rows_shift s ks, e]
/-- no square belongs to two pairs -/
theorem Last.uniq {hi : Int} : ∀ {rs : List Int} {p : Int}, Last hi p rs → ∀ r ∈ rs, ∀ r' ∈ rs, ∀ b, Win r b → Win r' b → r = r'
  | [], _, _, r, hr, _, _, _, _, _ => by cases hr
  | q :: rs, p, h, r, hr, r', hr', b, h1, h2 => by
    rcases List.mem_cons.1 hr with e | hr <;> rcases List.mem_cons.1 hr' with e' | hr'
    · rw [e, e']
    · have := h.2.2.bd r' hr'; unfold Win at h1 h2; omega
    · have := h.2.2.bd r hr; unfold Win at h1 h2; omega
    · exact Last.uniq h.2.2 r hr r' hr' b h1 h2

theorem ok_start (ks : List Nat) : Ok (first ks) (start ks) := by
  have hl := rows_last ks 22 (by decide)
  have ex : ∀ a, GX BE.F (first ks).K a = a := by intro a; simp only [GX, first, g_zero]
  have e1 : sX (first ks).K = 0 := rfl
  have e2 : sY (first ks).K = 0 := rfl
  show Last (22 + 4 * (pad ks : Int)) 22 (rows 22 ks) ∧ Rp CN BE.F BE.D BE.N0 (first ks).K (rows 22 ks) 0 0 (start ks)
  refine ⟨hl, rfl, fun a b h _ => ?_, fun r hr a b hw ha => ?_⟩
  · rw [ex] at h ⊢
    show (match (rows 22 ks).find? fun r => decide (Win r (b + 0)) with
      | some r => if -77 ≤ a + 0 then Cb CN (a + 0) (b + 0 - r) || Ex (a + 0 - r) (b + 0 - r) else bd BE.N0 (a + 0) (GY BE.F (first ks).K (b + 0))
      | none => bd BE.N0 (a + 0) (GY BE.F (first ks).K (b + 0))) = _
    rw [Int.add_zero, Int.add_zero]
    split
    · rename_i r hf
      have h1 := List.find?_some hf
      have h1 := of_decide_eq_true h1
      have h2 := List.mem_of_find?_eq_some hf
      rcases h with h | h
      · exact absurd (by rw [e2, Int.sub_zero]; exact h1) (h r h2)
      · rw [ite_eq_right (by omega)]
    · rfl
  · rw [ex] at ha ⊢
    rw [e2, Int.sub_zero] at hw
    show (match (rows 22 ks).find? fun r => decide (Win r (b + 0)) with
      | some r => if -77 ≤ a + 0 then Cb CN (a + 0) (b + 0 - r) || Ex (a + 0 - r) (b + 0 - r) else bd BE.N0 (a + 0) (GY BE.F (first ks).K (b + 0))
      | none => bd BE.N0 (a + 0) (GY BE.F (first ks).K (b + 0))) = _
    rw [Int.add_zero, Int.add_zero, e1, e2, Int.sub_zero, Int.sub_zero]
    split
    · rename_i r' hf
      have h1 := List.find?_some hf
      have h1 := of_decide_eq_true h1
      have h2 := List.mem_of_find?_eq_some hf
      rw [hl.uniq r' h2 r hr b h1 hw, ite_eq_left ha]
    · rename_i hf
      have := List.find?_eq_none.1 hf r hr
      exact absurd (decide_eq_true hw) this

/-- the configuration before block `i` -/
def cf (ks : List Nat) : Nat → Cf
  | 0 => first ks
  | i + 1 => (cf ks i).next
/-- the turns of block `i` -/
def blk (ks : List Nat) (i : Nat) : List Bool := (cf ks i).word
/-- the time when block `i` begins -/
def time (ks : List Nat) : Nat → Nat := LSpiral.time (blk ks)
theorem at_block (ks : List Nat) : ∀ i, Ok (cf ks i) (run (time ks i) (start ks))
  | 0 => ok_start ks
  | i + 1 => by
    rw [show time ks (i + 1) = time ks i + (blk ks i).length from rfl, run_add]
    exact (at_block ks i).next.2
/-- Block `i` of the run from `start ks` consists of exactly the turns `blk ks i`, for every `i`. -/
theorem all_blocks (ks : List Nat) (i : Nat) : foll (blk ks i) (run (time ks i) (start ks)) := (at_block ks i).next.1

/-! ## The message -/
/-- one `eat` for every pair of joints, and `k` times `wait` for a distance `64 + 8 k` -/
def sched : List Nat → List Ph
  | [] => [.eat]
  | k :: ks => .eat :: (List.replicate k .wait ++ sched ks)
def iter : Nat → Cf → Cf
  | 0, c => c
  | i + 1, c => iter i c.next
theorem iter_next : ∀ (i : Nat) (c : Cf), iter (i + 1) c = (iter i c).next
  | 0, _ => rfl
  | i + 1, c => iter_next i c.next
theorem cf_iter (ks : List Nat) : ∀ i, cf ks i = iter i (first ks)
  | 0 => rfl
  | i + 1 => by rw [iter_next, cf, cf_iter ks i]
theorem tail_next (c : Cf) (h : c.ph = .tail) : c.next.ph = .tail := by
  obtain ⟨ph, rs, K, o⟩ := c; cases h; rfl
theorem tail_iter : ∀ (i : Nat) (c : Cf), c.ph = .tail → (iter i c).ph = .tail
  | 0, _, h => h
  | i + 1, c, h => tail_iter i _ (tail_next c h)
theorem wait_iter {ks : List Nat} (ih : ∀ K o i, (iter i ⟨.eat, rows 22 ks, K, o⟩).ph = (sched ks).getD i .tail) : ∀ (k : Nat) (K : Par) (o : Int) (i : Nat),
    (iter i ⟨.wait, rows (-34) (k :: ks), K, o⟩).ph = (List.replicate (k + 1) Ph.wait ++ sched ks).getD i .tail
  | k, K, o, 0 => rfl
  | 0, K, o, i + 1 => by
    rw [iter, rows, Cf.next, ite_eq_left (by decide), rows_shift]
    exact ih _ _ i
  | k + 1, K, o, i + 1 => by
    rw [iter, rows, Cf.next, ite_eq_right (by omega)]
    have e : ((-34 + 64 + 8 * ((k + 1 : Nat) : Int)) :: rows (-34 + 64 + 8 * ((k + 1 : Nat) : Int)) ks).map (· - 8) = rows (-34) (k :: ks) := by
      have e : -34 + 64 + 8 * ((k + 1 : Nat) : Int) - 8 = -34 + 64 + 8 * k := by omega
      rw [List.map_cons, rows_shift, rows, e]
    rw [e, wait_iter ih k _ _ i]; rfl
theorem eat_iter : ∀ (ks : List Nat) (K : Par) (o : Int) (i : Nat), (iter i ⟨.eat, rows 22 ks, K, o⟩).ph = (sched ks).getD i .tail
  | _, _, _, 0 => by rename_i ks _ _; cases ks <;> rfl
  | [], K, o, i + 1 => by rw [iter, tail_iter i _ rfl]; rfl
  | 0 :: ks, K, o, i + 1 => by
    rw [iter, rows, Cf.next, ite_eq_left (by decide), rows_shift]
    exact eat_iter ks _ _ i
  | (k + 1) :: ks, K, o, i + 1 => by
    rw [iter, rows, Cf.next, ite_eq_right (by omega)]
    have e : ((22 + 64 + 8 * ((k + 1 : Nat) : Int)) :: rows (22 + 64 + 8 * ((k + 1 : Nat) : Int)) ks).map (· - 64) = rows (-34) (k :: ks) := by
      have e : 22 + 64 + 8 * ((k + 1 : Nat) : Int) - 64 = -34 + 64 + 8 * k := by omega
      rw [List.map_cons, rows_shift, rows, e]
    rw [e, wait_iter (eat_iter ks) k _ _ i]; rfl
/-- The message can be read off from the run: the kinds of the blocks are `sched ks`, and `tail` from then on. -/
theorem kinds (ks : List Nat) (i : Nat) : (cf ks i).ph = (sched ks).getD i .tail := by rw [cf_iter]; exact eat_iter ks _ _ i

/-! ## The runs are not periodic -/
theorem next_b1 (c : Cf) : c.K.b1 + 4 ≤ c.next.K.b1 := by
  obtain ⟨ph, rs, K, o⟩ := c
  cases ph <;> cases rs <;> simp only [Cf.next] <;> (repeat' split) <;> first | omega | (simp only []; omega)
theorem cf_b1 (ks : List Nat) : ∀ i, 4 * i ≤ (cf ks i).K.b1
  | 0 => Nat.zero_le _
  | i + 1 => by have := cf_b1 ks i; have := next_b1 (cf ks i); show _ ≤ (cf ks i).next.K.b1; omega
theorem rep_reps : ∀ n, rep U2.w n = reps n
  | 0 => rfl
  | n + 1 => by rw [rep, reps, rep_reps n]; rfl
/-- in the regular blocks one wall grows without bound -/
theorem tail_wall (ks : List Nat) (i : Nat) (hi : (sched ks).length ≤ i) :
    ∃ pre rest, blk ks i = pre ++ (reps (9 + (cf ks i).K.b1) ++ (U4.w ++ rest)) := by
  have h0 : (cf ks i).ph = .tail := by rw [kinds, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]; rfl
  have hr : (cf ks i).rs = [] := by
    have := at_block ks i
    generalize cf ks i = c at *
    obtain ⟨ph, rs, K, o⟩ := c; cases h0; exact this.1
  have e : blk ks i = turns BZ.F BZ.all (cf ks i).K [] := by rw [blk, Cf.word, h0, hr]
  rw [e]
  generalize (cf ks i).K = K
  have hl : BZ.L0 = BZ.L0.take 20 ++ BZ.L0.drop 20 := (List.take_append_drop ..).symm
  have hw : words (((BZ.L0.drop 20).map (full BZ.F K)).flatMap (sg [])) =
      rep U2.w 6 ++ (rep U2.w (2 + K.b1) ++ (rep U2.w 1 ++ ((U4.w ++ []) ++ []))) := rfl
  refine ⟨words (((BZ.L0.take 20).map (full BZ.F K)).flatMap (sg [])),
    words (((BZ.L1 ++ (BZ.L2 ++ BZ.L3)).map (full BZ.F K)).flatMap (sg [])), ?_⟩
  rw [turns, path, BZ.all, List.map_nil, List.map_append, List.flatMap_append, words_append]
  conv => lhs; rw [hl]
  rw [List.map_append, List.flatMap_append, words_append, hw, rep_reps, rep_reps, rep_reps, List.append_nil, List.append_nil]
  simp only [List.append_assoc]
  rw [LSpiral.halves (n := 2 + K.b1 + 1) rfl, LSpiral.halves (n := 9 + K.b1) (by omega)]
theorem time_ge (ks : List Nat) : ∀ k, k ≤ time ks ((sched ks).length + k)
  | 0 => Nat.zero_le _
  | k + 1 => by
    have h := time_ge ks k
    obtain ⟨pre, rest, e⟩ := tail_wall ks ((sched ks).length + k) (by omega)
    have h2 : 0 < (blk ks ((sched ks).length + k)).length := by
      rw [e, List.length_append, List.length_append, reps_length]; omega
    rw [show time ks ((sched ks).length + (k + 1)) = time ks ((sched ks).length + k) + (blk ks ((sched ks).length + k)).length from rfl]; omega
/-- the turn made at time `t`: `true` is left (black square), `false` is right (white square) -/
def turn (ks : List Nat) (t : Nat) : Bool := LSpiral.turnOf (start ks) t
/-- For no period `P > 0` does the sequence of turns ever become periodic. -/
theorem never_periodic (ks : List Nat) (P : Nat) (hP : 0 < P) : ¬ ∃ N, ∀ t, N ≤ t → turn ks (t + P) = turn ks t := by
  apply LSpiral.not_periodic (turn ks) U4.w (by decide) P hP
  intro N
  obtain ⟨pre, rest, e⟩ := tail_wall ks ((sched ks).length + N) (by omega)
  have h := all_blocks ks ((sched ks).length + N)
  rw [e] at h
  have h := (LSpiral.foll_split _ _ _ h).2
  have hb := cf_b1 ks ((sched ks).length + N)
  refine ⟨time ks ((sched ks).length + N) + pre.length, 9 + (cf ks ((sched ks).length + N)).K.b1, rest, ?_, by omega, fun i hi => ?_⟩
  · have := time_ge ks N; omega
  · have := foll_get _ _ h i hi
    rw [← run_add, ← run_add, ← Nat.add_assoc] at this
    exact this

/-! ## Finite support, and the model of `LangtonsAnt` -/
theorem start_box (ks : List Nat) (a b : Int) (h : (start ks).black a b = true) :
    -184 ≤ a ∧ a < 4 * pad ks + 300 ∧ -144 ≤ b ∧ b < 4 * pad ks + 400 := by
  have hl := rows_last ks 22 (by decide)
  have base : bd BE.N0 a (GY BE.F (first ks).K b) = true → -184 ≤ a ∧ a < 4 * pad ks + 300 ∧ -144 ≤ b ∧ b < 4 * pad ks + 400 := by
    intro h
    rw [bd, Bool.and_eq_true, decide_eq_true_eq] at h
    have h := h.1
    simp only [GY, BE.F, first, g_zero] at h
    unfold InW g at h
    (repeat' split at h) <;> omega
  simp only [start] at h
  split at h
  · rename_i r hf
    have h1 := List.find?_some hf
    have h1 : Win r b := of_decide_eq_true h1
    have h2 := hl.bd r (List.mem_of_find?_eq_some hf)
    unfold Win at h1
    split at h
    · rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Cb, bd, Bool.and_eq_true, decide_eq_true_eq] at h
        have h := h.1; unfold InW at h; omega
      · have := Ex_spec h; omega
    · exact base h
  · exact base h
/-- the same start in the model of `LangtonsAnt` -/
def lStart (ks : List Nat) : LangtonsAnt.State := { board := fun p => (start ks).black p.1 p.2, pos := (24, 0), dir := .north }
theorem start_finite (ks : List Nat) : LangtonsAnt.FiniteSupport (lStart ks).board := by
  refine ⟨(List.range (4 * pad ks + 600)).flatMap fun u : Nat => (List.range (4 * pad ks + 600)).map fun v : Nat => ((u : Int) - 184, (v : Int) - 144), ?_⟩
  rintro ⟨a, b⟩ h
  have := start_box ks a b h
  rw [List.mem_flatMap]
  refine ⟨(a + 184).toNat, List.mem_range.2 (by omega), List.mem_map.2 ⟨(b + 144).toNat, List.mem_range.2 (by omega), ?_⟩⟩
  rw [Prod.mk.injEq]; constructor <;> omega
/-- From none of these starts does the ant ever enter a highway of any positive period or any drift. -/
theorem no_highway (ks : List Nat) {t P : Nat} {v : LangtonsAnt.Point} (hP : 0 < P) : ¬ LangtonsAnt.HighwayFrom (lStart ks) t P v := by
  intro h
  have hs : LangtonsAnt.SameState (lStart ks) (start ks) := ⟨fun _ _ => rfl, rfl, rfl⟩
  refine never_periodic ks P hP ⟨t, fun n hn => ?_⟩
  have := h.read_periodic hn
  simp only [LangtonsAnt.readColor] at this
  rw [(hs.run _).read, (hs.run _).read] at this
  exact this
end JointMessage
