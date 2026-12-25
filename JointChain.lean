import JointChainCheck0
import JointChainCheck1
import JointChainCheck2
import JointChainCheck3
import JointChainNext
import HighwayCounterexample
/-
Finite starts whose spirals meet any number of joints before they become regular.

For every `j` there is a finite start (`start j`, `start_finite`) whose L-shaped spiral has `j + 3` pairs of
joints in one wall and four extra black squares per pair outside.  Block `i` of the run is the explicit word
`blk j i` (`all_blocks`):

* `i = 0, ..., j + 2`: 32 laps on which the concave corner meets the next pair of joints;
* `i = j + 3, j + 4, ...`: 4 laps each of a regular spiral, for ever.

The sequence of turns is not eventually periodic (`never_periodic`), so the ant never enters a highway (`no_highway`).
The number of joints is finite for each start: this is irregularity for as long as we like, not for ever.
Core library only, no `native_decide`.
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace JointChain
open Langton

/-! ## The four families -/
theorem std3 : Std P3.F := ⟨⟨by decide, by decide, by decide, by decide, .inr (.inr rfl)⟩, rfl, rfl, rfl⟩
theorem std2 : Std P2.F := ⟨⟨by decide, by decide, by decide, by decide, .inl rfl⟩, rfl, rfl, rfl⟩
theorem std1 : Std P1.F := ⟨⟨by decide, by decide, by decide, by decide, .inl rfl⟩, rfl, rfl, rfl⟩
theorem std0 : Std P0.F := ⟨⟨by decide, by decide, by decide, by decide, .inl rfl⟩, rfl, rfl, rfl⟩
theorem ex_one (u v : Int) : ex 1 u v = false := rfl
theorem ex_zero (u v : Int) : ex 0 u v = false := rfl

/-- the turns of a block, with `K` inserted periods -/
def turns (F : Fam) (l : List It) (K : Par) : List Bool := words (l.map (full F K))

/-- a block of laps and the change of the family after it -/
theorem pass {F F' : Fam} {D M N N1 D' N' n n' p d : Nat} {l : List It} {K K' K0 : Par} {hp : Bool} {ly : Int → Int}
    {ox oy s : Int} {t : State} {q r : Nat} (hF : Std F) (hF' : Std F')
    (G : Good F M l (24, 0, 0, 1) (24 + s, s, 0, 1) N 41680 0 N1 p d) (hD : Nat.beq (Nat.land D M) D = true)
    (hn : 2 ≤ n → 115 < F.y2 ∧ (bd M 67 76 && (bd M 67 80 && (bd M 99 112 && bd M 102 115))) = true)
    (hs : s = q * 4) (hs' : s = r * 8) (h1 : K'.a1 = K.a1 + q) (h2 : K'.a2 = K.a2 + r) (h3 : K'.b1 = K.b1 + 2 * q)
    (h4 : K0.a1 = q) (h5 : K0.a2 = r)
    (hex : ∀ u v, ex n u v = ((hp && P1 u v) || ex n' (u - s) (v - s)))
    (hY : ∀ b, ∃ δ, GY F K b = ly δ ∧ GY F' K' (b + s) = GY F' K0 (δ + s) ∧ (hp = true →
      (76 ≤ δ ∧ δ ≤ 115) ∨ (76 ≤ b - sY K ∧ b - sY K ≤ 115) → b - sY K = δ))
    (hc : ∀ a b, cell D N1 D' N' hp a (ly b) (GX F' K0 (a + s)) (GY F' K0 (b + s)) a b = true)
    (h : Rep F D N n K ox oy t) :
    foll (turns F l K) t ∧ Rep F' D' N' n' K' (ox - s) (oy - s) (run (turns F l K).length t) := by
  obtain ⟨b1, b2, b3⟩ := h.block hF G (sub_mask hD) hn
  refine ⟨b1, Rep.next ly ?_ b3 ?_ ?_ hex (hX hF hF' hs hs' h1 h2 h4 h5) hY hc⟩
  · exact b2
  · simp only [sX, h1, h2]; omega
  · simp only [sY, h3]; omega

theorem outX {F : Fam} (h : Std F) {K0 : Par} {s : Int} (hs : (K0.a1 = 16 ∧ K0.a2 = 8 ∧ s = 64) ∨ (K0.a1 = 2 ∧ K0.a2 = 1 ∧ s = 8))
    (a : Int) (ha : ¬ (-248 ≤ a ∧ a < 168)) : ¬ (-184 ≤ GX F K0 (a + s) ∧ GX F K0 (a + s) < 104) := by
  simp only [GX, h.x1, h.x2]
  rcases hs with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ <;> rw [h1, h2] <;> unfold g <;> (repeat' split) <;> omega
theorem out33 (b : Int) (hb : ¬ (-208 ≤ b ∧ b < 464)) : ¬ (-144 ≤ g 137 64 1 b ∧ g 137 64 1 b < 336) ∧
    ¬ (-144 ≤ GY P3.F KA (b + 64) ∧ GY P3.F KA (b + 64) < 336) := by
  simp only [GY, P3.F, KA, g_zero]
  constructor <;> unfold g <;> (repeat' split) <;> omega
theorem out64 {F : Fam} (h1 : F.y1 = -28) (h2 : F.p2 = 4) (h3 : 28 ≤ F.y2 ∧ F.y2 ≤ 156) (b : Int) (hb : ¬ (-208 ≤ b ∧ b < 464)) :
    ¬ (-144 ≤ id b ∧ id b < 336) ∧ ¬ (-144 ≤ GY F KB (b + 64) ∧ GY F KB (b + 64) < 336) := by
  rw [GY_one h1 h2 rfl]
  simp only [KB, id]
  constructor
  · omega
  · unfold g; (repeat' split) <;> omega
theorem out00 (b : Int) (hb : ¬ (-208 ≤ b ∧ b < 464)) : ¬ (-144 ≤ g 28 4 2 b ∧ g 28 4 2 b < 336) ∧
    ¬ (-144 ≤ GY P0.F KC (b + 8) ∧ GY P0.F KC (b + 8) < 336) := by
  simp only [GY, P0.F, KC, g_zero]
  constructor <;> unfold g <;> (repeat' split) <;> omega

/-! ## The five steps -/
theorem step33 {K K' : Par} {j : Nat} {ox oy : Int} {t : State} (h1 : K'.a1 = K.a1 + 16) (h2 : K'.a2 = K.a2 + 8)
    (h3 : K'.b1 = K.b1 + 32) (h4 : K.b2 = j + 1) (h4' : K'.b2 = j) (h5 : K'.b3 = K.b3 + 16)
    (h : Rep P3.F P3.D P3.B0 (j + 4) K ox oy t) :
    foll (turns P3.F P3.all K) t ∧ Rep P3.F P3.D P3.B0 (j + 3) K' (ox - 64) (oy - 64) (run (turns P3.F P3.all K).length t) :=
  pass (q := 16) (r := 8) (K0 := KA) std3 std3 P3.good (by decide +kernel) (fun _ => ⟨by decide, by decide +kernel⟩) rfl rfl h1 h2 h3 rfl rfl
    (fun u v => ex_succ (j + 2) u v) (hY33 (c := 0) rfl h3 h4 h4' h5) (cmp_spec c33 (outX std3 (.inl ⟨rfl, rfl, rfl⟩)) out33) h
theorem step32 {K K' : Par} {ox oy : Int} {t : State} (h1 : K'.a1 = K.a1 + 16) (h2 : K'.a2 = K.a2 + 8)
    (h3 : K'.b1 = K.b1 + 32) (h4 : K.b2 = 0) (h5 : K'.b2 = K.b3 + 16) (h6 : K'.b3 = 0)
    (h : Rep P3.F P3.D P3.B0 3 K ox oy t) :
    foll (turns P3.F P3.all K) t ∧ Rep P2.F P2.D P2.B0 2 K' (ox - 64) (oy - 64) (run (turns P3.F P3.all K).length t) :=
  pass (q := 16) (r := 8) (K0 := KB) std3 std2 P3.good (by decide +kernel) (fun _ => ⟨by decide, by decide +kernel⟩) rfl rfl h1 h2 h3 rfl rfl
    (fun u v => ex_succ 1 u v)
    (hY64 (B := K.b3) (c := 156) (by decide) (fun b => by simp only [GY, P3.F, h4, g_zero]; rfl)
      (fun b => by rw [GY_one rfl rfl h6, h5, h3]; rfl) (fun b => GY_one rfl rfl rfl b) (fun _ => by decide))
    (cmp_spec c32 (outX std2 (.inl ⟨rfl, rfl, rfl⟩)) (out64 rfl rfl (by decide))) h
theorem step21 {K K' : Par} {ox oy : Int} {t : State} (h1 : K'.a1 = K.a1 + 16) (h2 : K'.a2 = K.a2 + 8)
    (h3 : K'.b1 = K.b1 + 32) (h4 : K.b3 = 0) (h5 : K'.b2 = K.b2 + 16) (h6 : K'.b3 = 0)
    (h : Rep P2.F P2.D P2.B0 2 K ox oy t) :
    foll (turns P2.F P2.all K) t ∧ Rep P1.F P1.D P1.B0 1 K' (ox - 64) (oy - 64) (run (turns P2.F P2.all K).length t) :=
  pass (q := 16) (r := 8) (K0 := KB) std2 std1 P2.good (by decide +kernel) (fun _ => ⟨by decide, by decide +kernel⟩) rfl rfl h1 h2 h3 rfl rfl
    (fun u v => ex_succ 0 u v)
    (hY64 (B := K.b2) (c := 92) (by decide) (fun b => by rw [GY_one rfl rfl h4]; rfl)
      (fun b => by rw [GY_one rfl rfl h6, h5, h3]; rfl) (fun b => GY_one rfl rfl rfl b) (fun _ => by decide))
    (cmp_spec c21 (outX std1 (.inl ⟨rfl, rfl, rfl⟩)) (out64 rfl rfl (by decide))) h
theorem step10 {K K' : Par} {ox oy : Int} {t : State} (h1 : K'.a1 = K.a1 + 16) (h2 : K'.a2 = K.a2 + 8)
    (h3 : K'.b1 = K.b1 + 32) (h4 : K.b3 = 0) (h5 : K'.b2 = K.b2 + 16) (h6 : K'.b3 = 0)
    (h : Rep P1.F P1.D P1.B0 1 K ox oy t) :
    foll (turns P1.F P1.all K) t ∧ Rep P0.F P0.D P0.B0 0 K' (ox - 64) (oy - 64) (run (turns P1.F P1.all K).length t) :=
  pass (q := 16) (r := 8) (K0 := KB) std1 std0 P1.good (by decide +kernel) (fun h => absurd h (by decide)) rfl rfl h1 h2 h3 rfl rfl
    (fun u v => rfl)
    (hY64 (B := K.b2) (c := 28) (by decide) (fun b => by rw [GY_one rfl rfl h4]; rfl)
      (fun b => by rw [GY_one rfl rfl h6, h5, h3]; rfl) (fun b => GY_one rfl rfl rfl b) (fun h => by cases h))
    (cmp_spec c10 (outX std0 (.inl ⟨rfl, rfl, rfl⟩)) (out64 rfl rfl (by decide))) h
theorem step00 {K K' : Par} {B : Nat} {ox oy : Int} {t : State} (h1 : K'.a1 = K.a1 + 2) (h2 : K'.a2 = K.a2 + 1)
    (h3 : K'.b1 = K.b1 + 4) (h4 : K.b2 = B + 2) (h4' : K'.b2 = B + 2) (h5 : K.b3 = 0) (h6 : K'.b3 = 0)
    (h : Rep P0.F P0.D P0.B0 0 K ox oy t) :
    foll (turns P0.F P0.all K) t ∧ Rep P0.F P0.D P0.B0 0 K' (ox - 8) (oy - 8) (run (turns P0.F P0.all K).length t) :=
  pass (q := 2) (r := 1) (K0 := KC) std0 std0 P0.good (by decide +kernel) (fun h => absurd h (by decide)) rfl rfl h1 h2 h3 rfl rfl
    (fun u v => rfl) (hY00 h3 h4 h4' h5 h6) (cmp_spec c00 (outX std0 (.inr ⟨rfl, rfl, rfl⟩)) out00) h

/-! ## The starts and their runs -/
/-- inserted periods while `j - i + 3` pairs are left -/
def KP (j i : Nat) : Par := ⟨16 * i, 8 * i, 32 * i, j - i, 16 * i⟩
/-- inserted periods with fewer than three pairs left, `k` regular blocks after the last pair -/
def KT (m k : Nat) : Par := ⟨16 * m + 2 * k, 8 * m + k, 32 * m + 4 * k, 16 * m, 0⟩
/-- the turns of block `i` -/
def blk (j i : Nat) : List Bool :=
  if i ≤ j then turns P3.F P3.all (KP j i) else
  if i = j + 1 then turns P2.F P2.all (KT (j + 1) 0) else
  if i = j + 2 then turns P1.F P1.all (KT (j + 2) 0) else turns P0.F P0.all (KT (j + 3) (i - (j + 3)))
/-- the start with `j + 3` pairs of joints; the ant is at `(24, 0)` and faces north -/
def start (j : Nat) : State where
  black a b := bd P3.B0 a (GY P3.F (KP j 0) b) || ex (j + 3) a b
  x := 24
  y := 0
  dx := 0
  dy := 1
theorem rep0 (j : Nat) : Rep P3.F P3.D P3.B0 (j + 3) (KP j 0) 0 0 (start j) := by
  refine ⟨rfl, fun a b _ => ?_⟩
  have e : GX P3.F (KP j 0) a = a := by simp only [GX, KP, Nat.mul_zero, g_zero]
  rw [e]; simp [start, sX, sY, KP]

/-- the board at the beginning of block `i` -/
structure At (j i : Nat) (t : State) : Prop where
  three : i ≤ j → Rep P3.F P3.D P3.B0 (j - i + 3) (KP j i) (-64 * i) (-64 * i) t
  two : i = j + 1 → Rep P2.F P2.D P2.B0 2 (KT (j + 1) 0) (-64 * i) (-64 * i) t
  one : i = j + 2 → Rep P1.F P1.D P1.B0 1 (KT (j + 2) 0) (-64 * i) (-64 * i) t
  zero : ∀ k, i = j + 3 + k → Rep P0.F P0.D P0.B0 0 (KT (j + 3) k) (-64 * (j + 3 : Nat) - 8 * k) (-64 * (j + 3 : Nat) - 8 * k) t
theorem Rep.move {F D N n K ox oy ox' oy' t} (h : Rep F D N n K ox oy t) (h1 : ox = ox') (h2 : oy = oy') : Rep F D N n K ox' oy' t := by
  subst h1; subst h2; exact h

theorem At.next {j i : Nat} {t : State} (h : At j i t) : foll (blk j i) t ∧ At j (i + 1) (run (blk j i).length t) := by
  rcases (by omega : i < j ∨ i = j ∨ i = j + 1 ∨ i = j + 2 ∨ j + 3 ≤ i) with hi | hi | hi | hi | hi
  · have e : blk j i = turns P3.F P3.all (KP j i) := by rw [blk, ite_eq_left (by omega)]
    obtain ⟨r, hr⟩ : ∃ r, j - i = r + 1 := ⟨j - i - 1, by omega⟩
    have h0 := h.three (by omega)
    rw [show j - i + 3 = r + 4 by omega] at h0
    have s := step33 (K' := KP j (i + 1)) (j := r) (by simp only [KP]; omega) (by simp only [KP]; omega) (by simp only [KP]; omega)
      hr (by simp only [KP]; omega) (by simp only [KP]; omega) h0
    rw [e]
    refine ⟨s.1, fun _ => ?_, fun h => absurd h (by omega), fun h => absurd h (by omega), fun k h => absurd h (by omega)⟩
    rw [show j - (i + 1) + 3 = r + 3 by omega]
    exact s.2.move (by omega) (by omega)
  · subst hi
    have e : blk i i = turns P3.F P3.all (KP i i) := by rw [blk, ite_eq_left (by omega)]
    have h0 := h.three (by omega)
    rw [Nat.sub_self] at h0
    have s := step32 (K' := KT (i + 1) 0) (by simp only [KP, KT]; omega) (by simp only [KP, KT]; omega) (by simp only [KP, KT]; omega)
      (by simp only [KP]; omega) (by simp only [KP, KT]; omega) rfl h0
    rw [e]
    exact ⟨s.1, fun h => absurd h (by omega), fun _ => s.2.move (by omega) (by omega), fun h => absurd h (by omega),
      fun k h => absurd h (by omega)⟩
  · have e : blk j i = turns P2.F P2.all (KT (j + 1) 0) := by rw [blk, ite_eq_right (by omega), ite_eq_left hi]
    have s := step21 (K' := KT (j + 2) 0) (by simp only [KT]; omega) (by simp only [KT]; omega) (by simp only [KT]; omega)
      rfl (by simp only [KT]; omega) rfl (h.two hi)
    rw [e]
    exact ⟨s.1, fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ => s.2.move (by omega) (by omega),
      fun k h => absurd h (by omega)⟩
  · have e : blk j i = turns P1.F P1.all (KT (j + 2) 0) := by rw [blk, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hi]
    have s := step10 (K' := KT (j + 3) 0) (by simp only [KT]; omega) (by simp only [KT]; omega) (by simp only [KT]; omega)
      rfl (by simp only [KT]; omega) rfl (h.one hi)
    rw [e]
    refine ⟨s.1, fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega), fun k h => ?_⟩
    obtain rfl : k = 0 := by omega
    exact s.2.move (by omega) (by omega)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    have e : blk j (j + 3 + k) = turns P0.F P0.all (KT (j + 3) k) := by
      rw [blk, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show j + 3 + k - (j + 3) = k by omega]
    have s := step00 (K' := KT (j + 3) (k + 1)) (B := 16 * j + 46) (by simp only [KT]; omega) (by simp only [KT]; omega)
      (by simp only [KT]; omega) (by simp only [KT]; omega) (by simp only [KT]; omega) rfl rfl (h.zero k rfl)
    rw [e]
    refine ⟨s.1, fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega), fun k' h => ?_⟩
    obtain rfl : k' = k + 1 := by omega
    exact s.2.move (by omega) (by omega)

/-- the time when block `i` begins -/
def time (j : Nat) : Nat → Nat := LSpiral.time (blk j)
theorem at_block (j : Nat) : ∀ i, At j i (run (time j i) (start j))
  | 0 => ⟨fun _ => (rep0 j).move (by omega) (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega), fun k h => absurd h (by omega)⟩
  | i + 1 => by
    rw [show time j (i + 1) = time j i + (blk j i).length from rfl, run_add]
    exact (at_block j i).next.2
/-- Block `i` of the run from `start j` consists of exactly the turns `blk j i`, for every `i`. -/
theorem all_blocks (j i : Nat) : foll (blk j i) (run (time j i) (start j)) := (at_block j i).next.1

/-! ## The runs are not periodic -/
theorem rep_reps : ∀ n, rep W3.w n = reps n
  | 0 => rfl
  | n + 1 => by rw [rep, reps, rep_reps n]; rfl
/-- in the regular blocks one wall grows without bound -/
theorem tail_wall (j k : Nat) : ∃ pre rest, blk j (j + 3 + k) = pre ++ (reps (32 * j + 105 + 4 * k) ++ (W5.w ++ rest)) := by
  have e : blk j (j + 3 + k) = turns P0.F P0.all (KT (j + 3) k) := by
    rw [blk, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show j + 3 + k - (j + 3) = k by omega]
  have hl : P0.L0 = P0.L0.take 22 ++ P0.L0.drop 22 := (List.take_append_drop ..).symm
  have hw : words ((P0.L0.drop 22).map (full P0.F (KT (j + 3) k))) =
      rep W3.w 6 ++ (rep W3.w (2 + (KT (j + 3) k).b1) ++ (rep W3.w 1 ++ ((W5.w ++ []) ++ []))) := rfl
  refine ⟨words ((P0.L0.take 22).map (full P0.F (KT (j + 3) k))),
    words ((P0.L1 ++ (P0.L2 ++ P0.L3)).map (full P0.F (KT (j + 3) k))), ?_⟩
  rw [e, turns, P0.all, List.map_append, words_append]
  conv => lhs; rw [hl]
  rw [List.map_append, words_append, hw, rep_reps, rep_reps, rep_reps, List.append_nil, List.append_nil]
  simp only [List.append_assoc]
  rw [LSpiral.halves (n := 2 + (KT (j + 3) k).b1 + 1) rfl, LSpiral.halves (n := 32 * j + 105 + 4 * k) (by simp only [KT]; omega)]
theorem time_ge (j : Nat) : ∀ k, k ≤ time j (j + 3 + k)
  | 0 => Nat.zero_le _
  | k + 1 => by
    have h := time_ge j k
    obtain ⟨pre, rest, e⟩ := tail_wall j k
    have h2 : 0 < (blk j (j + 3 + k)).length := by
      rw [e, List.length_append, List.length_append, reps_length]; omega
    rw [show time j (j + 3 + (k + 1)) = time j (j + 3 + k) + (blk j (j + 3 + k)).length from rfl]; omega
/-- the turn made at time `t`: `true` is left (black square), `false` is right (white square) -/
def turn (j t : Nat) : Bool := LSpiral.turnOf (start j) t
/-- For no period `P > 0` does the sequence of turns ever become periodic. -/
theorem never_periodic (j P : Nat) (hP : 0 < P) : ¬ ∃ N, ∀ t, N ≤ t → turn j (t + P) = turn j t := by
  apply LSpiral.not_periodic (turn j) W5.w (by decide) P hP
  intro N
  obtain ⟨pre, rest, e⟩ := tail_wall j N
  have h := all_blocks j (j + 3 + N)
  rw [e] at h
  have h := (LSpiral.foll_split _ _ _ h).2
  refine ⟨time j (j + 3 + N) + pre.length, 32 * j + 105 + 4 * N, rest, ?_, by omega, fun i hi => ?_⟩
  · have := time_ge j N; omega
  · have := foll_get _ _ h i hi
    rw [← run_add, ← run_add, ← Nat.add_assoc] at this
    exact this

/-! ## Finite support, and the model of `LangtonsAnt` -/
theorem start_box (j : Nat) (a b : Int) (h : (start j).black a b = true) :
    -184 ≤ a ∧ a < 64 * j + 300 ∧ -144 ≤ b ∧ b < 64 * j + 400 := by
  simp only [start, Bool.or_eq_true] at h
  rcases h with h | h
  · rw [bd, Bool.and_eq_true, decide_eq_true_eq] at h
    have h := h.1
    simp only [GY, P3.F, KP, Nat.mul_zero, g_zero, Nat.sub_zero] at h
    unfold InW g at h
    (repeat' split at h) <;> omega
  · simp only [ex, List.any_eq_true, List.mem_range] at h
    obtain ⟨i, hi, hp⟩ := h
    have := P1_spec hp
    omega
/-- the same start in the model of `LangtonsAnt` -/
def lStart (j : Nat) : LangtonsAnt.State := { board := fun p => (start j).black p.1 p.2, pos := (24, 0), dir := .north }
theorem start_finite (j : Nat) : LangtonsAnt.FiniteSupport (lStart j).board := by
  refine ⟨(List.range (64 * j + 600)).flatMap fun u : Nat => (List.range (64 * j + 600)).map fun v : Nat => ((u : Int) - 184, (v : Int) - 144), ?_⟩
  rintro ⟨a, b⟩ h
  have := start_box j a b h
  rw [List.mem_flatMap]
  refine ⟨(a + 184).toNat, List.mem_range.2 (by omega), List.mem_map.2 ⟨(b + 144).toNat, List.mem_range.2 (by omega), ?_⟩⟩
  rw [Prod.mk.injEq]; constructor <;> omega
/-- From none of these starts does the ant ever enter a highway of any positive period or any drift. -/
theorem no_highway (j : Nat) {t P : Nat} {v : LangtonsAnt.Point} (hP : 0 < P) : ¬ LangtonsAnt.HighwayFrom (lStart j) t P v := by
  intro h
  have hs : LangtonsAnt.SameState (lStart j) (start j) := ⟨fun _ _ => rfl, rfl, rfl⟩
  refine never_periodic j P hP ⟨t, fun n hn => ?_⟩
  have := h.read_periodic hn
  simp only [LangtonsAnt.readColor] at this
  rw [(hs.run _).read, (hs.run _).read] at this
  exact this

/-! ## The joints are met -/
theorem infix_of_mem {F : Fam} (K : Par) {i : It} (hN : 1 ≤ i.N) : ∀ {l : List It}, i ∈ l → ∃ pre rest, turns F l K = pre ++ (i.W.w ++ rest)
  | [], h => by cases h
  | a :: l, h => by
    have e : turns F (a :: l) K = (full F K a).word ++ turns F l K := rfl
    rcases List.mem_cons.1 h with rfl | h
    · have hn : 1 ≤ (full F K i).N := iN_pos (iN_pos (iN_pos (iN_pos (iN_pos hN))))
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hn
      refine ⟨[], rep i.W.w n ++ turns F l K, ?_⟩
      rw [e, It.word, hn, Nat.add_comm, rep, List.append_assoc]; rfl
    · obtain ⟨pre, rest, h⟩ := infix_of_mem K hN h
      exact ⟨(full F K a).word ++ pre, rest, by rw [e, h, List.append_assoc]⟩
theorem P3.mem_W25 : (⟨W25, 12, 12, 1, .above, .above, .above, .below, .below⟩ : It) ∈ P3.all := List.mem_of_getElem? (i := 199) rfl
theorem P3.mem_W27 : (⟨W27, 14, 14, 1, .above, .above, .above, .below, .below⟩ : It) ∈ P3.all := List.mem_of_getElem? (i := 232) rfl
theorem P2.mem_W25 : (⟨W25, 12, 12, 1, .above, .above, .above, .below, .below⟩ : It) ∈ P2.all := List.mem_of_getElem? (i := 205) rfl
theorem P2.mem_W27 : (⟨W27, 14, 14, 1, .above, .above, .above, .below, .below⟩ : It) ∈ P2.all := List.mem_of_getElem? (i := 239) rfl
theorem P1.mem_W25 : (⟨W25, 12, 12, 1, .above, .above, .above, .below, .below⟩ : It) ∈ P1.all := List.mem_of_getElem? (i := 181) rfl
theorem P1.mem_W27 : (⟨W27, 14, 14, 1, .above, .above, .above, .below, .below⟩ : It) ∈ P1.all := List.mem_of_getElem? (i := 211) rfl
/-- On every block `i ≤ j + 2` the corner takes the forms of 149 and 265 turns (`W25`, `W27`), between the two
joints of a pair. Neither is a piece of the regular blocks `P0.all`. -/
theorem joints_met (j i : Nat) (hi : i ≤ j + 2) :
    (∃ pre rest, blk j i = pre ++ (W25.w ++ rest)) ∧ ∃ pre rest, blk j i = pre ++ (W27.w ++ rest) := by
  by_cases h1 : i ≤ j
  · rw [blk, ite_eq_left h1]
    exact ⟨infix_of_mem _ (by decide) P3.mem_W25, infix_of_mem _ (by decide) P3.mem_W27⟩
  · by_cases h2 : i = j + 1
    · rw [blk, ite_eq_right h1, ite_eq_left h2]
      exact ⟨infix_of_mem _ (by decide) P2.mem_W25, infix_of_mem _ (by decide) P2.mem_W27⟩
    · rw [blk, ite_eq_right h1, ite_eq_right h2, ite_eq_left (by omega)]
      exact ⟨infix_of_mem _ (by decide) P1.mem_W25, infix_of_mem _ (by decide) P1.mem_W27⟩
end JointChain
