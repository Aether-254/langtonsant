import TwelveSquareSpiral
/-
Checker for expanding spirals of any outline whose convex and concave corners are fixed words.

`TwelveSquareSpiral` (P. Cai / offroad-ant, MIT) proves one square spiral.  This file repeats its
argument for a variable description `S : Shape`.  The definitions and lemmas on words and events are
imported; the parts below that depend on the data (fold map, induction, window, replay) are adapted
from that file, with the data as parameters.  The new point is only this: a wall next to a concave
corner has constant length, so it is part of a fixed word, and the fold map does not see the notch.
Core library only, no `native_decide`.
-/
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
namespace LSpiral
open Langton

/-- `segs`: one double lap; `lx hx ly hy`: the cuts of the fold map;
`oy H`: the window is `-128 ≤ x < 128`, `-oy ≤ y < H - oy`. -/
structure Shape where
  segs : List Seg
  lx : Int
  hx : Int
  ly : Int
  hy : Int
  oy : Nat
  H : Nat

variable (S : Shape)

/-! ## The next double lap copies the previous one -/
def Shape.fx : Int → Int := fo S.lx S.hx
def Shape.fy : Int → Int := fo S.ly S.hy
def Shape.word (m : Nat) : List Bool := S.segs.flatMap (segW m)

def segOK (g : Seg) : Bool :=
  g.evW.all (fun e => okc S.lx S.hx e.1 (g.sx + g.ux) && okc S.ly S.hy e.2.1 (g.sy + g.uy))
  && ((g.uy == 0 && g.evV.all fun e => okr S.lx S.hx e.1 g.sx g.ux g.a && okc S.ly S.hy e.2.1 g.sy)
    || (g.ux == 0 && g.evV.all fun e => okc S.lx S.hx e.1 g.sx && okr S.ly S.hy e.2.1 g.sy g.uy g.a))
def Shape.ok : Bool := decide (S.lx + 8 ≤ S.hx) && decide (S.ly + 8 ≤ S.hy) && S.segs.all (segOK S)

theorem seg_partner (wx : S.lx + 8 ≤ S.hx) (wy : S.ly + 8 ≤ S.hy) (g : Seg) (h : segOK S g = true)
    (m : Nat) (a c : Int) : vl (segE (m + 1) g) a c = vl (segE m g) (S.fx a) (S.fy c) := by
  simp only [segOK, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨hw, hv⟩ := h
  have hW : vl (g.evW.map (sh (((m + 1 : Nat) : Int) * (g.sx + g.ux)) (((m + 1 : Nat) : Int) * (g.sy + g.uy)))) a c
      = vl (g.evW.map (sh ((m : Int) * (g.sx + g.ux)) ((m : Int) * (g.sy + g.uy)))) (S.fx a) (S.fy c) := by
    apply vl_congr
    intro e he
    have := hw e he
    exact and_congr (okc_spec wx this.1 m a) (okc_spec wy this.2 m c)
  unfold segE
  rw [vl_append, vl_append, hW]
  congr 1
  rw [vl_flatMap, vl_flatMap]
  have key : ((∀ j : Nat, j < g.a + m → ∀ e ∈ g.evV,
        ((e.1 + (((m + 1 : Nat) : Int) * g.sx + j * g.ux) = a ∧ e.2.1 + (((m + 1 : Nat) : Int) * g.sy + j * g.uy) = c)
          ↔ (e.1 + ((m : Int) * g.sx + j * g.ux) = S.fx a ∧ e.2.1 + ((m : Int) * g.sy + j * g.uy) = S.fy c)))
      ∧ ∀ e ∈ g.evV, ¬ (e.1 + (((m + 1 : Nat) : Int) * g.sx + ((g.a + m : Nat) : Int) * g.ux) = a
          ∧ e.2.1 + (((m + 1 : Nat) : Int) * g.sy + ((g.a + m : Nat) : Int) * g.uy) = c))
    ∨ ((∀ j : Nat, j < g.a + m → ∀ e ∈ g.evV,
        ((e.1 + (((m + 1 : Nat) : Int) * g.sx + ((j + 1 : Nat) : Int) * g.ux) = a
            ∧ e.2.1 + (((m + 1 : Nat) : Int) * g.sy + ((j + 1 : Nat) : Int) * g.uy) = c)
          ↔ (e.1 + ((m : Int) * g.sx + j * g.ux) = S.fx a ∧ e.2.1 + ((m : Int) * g.sy + j * g.uy) = S.fy c)))
      ∧ ∀ e ∈ g.evV, ¬ (e.1 + (((m + 1 : Nat) : Int) * g.sx + ((0 : Nat) : Int) * g.ux) = a
          ∧ e.2.1 + (((m + 1 : Nat) : Int) * g.sy + ((0 : Nat) : Int) * g.uy) = c)) := by
    rcases hv with ⟨h0, hv⟩ | ⟨h0, hv⟩
    · rw [h0]
      simp only [Int.mul_zero, Int.add_zero]
      cases hs : side S.lx S.hx g.sx g.ux a
      · right
        exact ⟨fun j hj e he => and_congr ((okr_false wx (hv e he).1 m a hs).1 j hj) (okc_spec wy (hv e he).2 m c),
          fun e he h' => (okr_false wx (hv e he).1 m a hs).2 h'.1⟩
      · left
        exact ⟨fun j hj e he => and_congr ((okr_true wx (hv e he).1 m a hs).1 j hj) (okc_spec wy (hv e he).2 m c),
          fun e he h' => (okr_true wx (hv e he).1 m a hs).2 h'.1⟩
    · rw [h0]
      simp only [Int.mul_zero, Int.add_zero]
      cases hs : side S.ly S.hy g.sy g.uy c
      · right
        exact ⟨fun j hj e he => and_congr (okc_spec wx (hv e he).1 m a) ((okr_false wy (hv e he).2 m c hs).1 j hj),
          fun e he h' => (okr_false wy (hv e he).2 m c hs).2 h'.2⟩
      · left
        exact ⟨fun j hj e he => and_congr (okc_spec wx (hv e he).1 m a) ((okr_true wy (hv e he).2 m c hs).1 j hj),
          fun e he h' => (okr_true wy (hv e he).2 m c hs).2 h'.2⟩
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [show g.a + (m + 1) = (g.a + m) + 1 from rfl, List.range_succ, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, vl_nil _ _ _ _ _ h2, List.append_nil]
    exact flatMap_congr' _ _ _ fun j hj => vl_congr _ _ _ _ _ _ _ _ _ (h1 j (List.mem_range.1 hj))
  · rw [show g.a + (m + 1) = (g.a + m) + 1 from rfl, List.range_succ_eq_map, List.flatMap_cons,
      vl_nil _ _ _ _ _ h2, List.nil_append, List.flatMap_map]
    exact flatMap_congr' _ _ _ fun j hj => vl_congr _ _ _ _ _ _ _ _ _ (h1 j (List.mem_range.1 hj))

/-- turns made at `(a, c)` during double lap `m` -/
def T (m : Nat) (a c : Int) : List Bool := vl (S.segs.flatMap (segE m)) a c
variable {S}
theorem partner (hk : S.ok = true) (m : Nat) (a c : Int) : T S (m + 1) a c = T S m (S.fx a) (S.fy c) := by
  simp only [Shape.ok, Bool.and_eq_true, decide_eq_true_eq] at hk
  unfold T
  rw [vl_flatMap, vl_flatMap]
  exact flatMap_congr' _ _ _ fun g hg => seg_partner S hk.1.1 hk.1.2 g (List.all_eq_true.1 hk.2 g hg) m a c

/-! ## The induction over double laps, from a state `s0` at the beginning of double lap 0 -/
structure Pos0 where
  x : Int
  y : Int
  dx : Int
  dy : Int
  sx : Int
  sy : Int
def closed (S : Shape) (p : Pos0) : Bool :=
  chain S.segs p.x p.y p.dx p.dy p.sx p.sy (p.x + p.sx, p.y + p.sy, p.dx, p.dy, p.sx, p.sy)

def tm (S : Shape) : Nat → Nat
  | 0 => 0
  | m + 1 => tm S m + (S.word m).length
def Z (S : Shape) (s0 : State) (m : Nat) : State := run (tm S m) s0
theorem Z_succ (s0 m) : Z S s0 (m + 1) = run (S.word m).length (Z S s0 m) := run_add _ _ _
def At (p : Pos0) (m : Nat) (s : State) : Prop :=
  s.x = p.x + m * p.sx ∧ s.y = p.y + m * p.sy ∧ s.dx = p.dx ∧ s.dy = p.dy

structure Inv (S : Shape) (p : Pos0) (s0 : State) (m : Nat) : Prop where
  pos : At p m (Z S s0 m)
  fol : foll (S.word m) (Z S s0 m)
  col : ∀ a c, (∃ k, T S (m + 1 + k) a c ≠ []) →
    (Z S s0 (m + 1)).black a c = (Z S s0 m).black (S.fx a) (S.fy c)

theorem evZ {p : Pos0} (hc : closed S p = true) {m s} (h : At p m s) :
    evS (S.word m) s = S.segs.flatMap (segE m) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [evS, h1, h2, h3, h4]
  exact (chain_spec m _ _ _ _ _ _ S.segs _ _ _ _ _ _ hc).1
theorem finZ {p : Pos0} (hc : closed S p = true) {m s} (h : At p m s) :
    finS (S.word m) s = (p.x + p.sx + m * p.sx, p.y + p.sy + m * p.sy, p.dx, p.dy) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [finS, h1, h2, h3, h4]
  exact (chain_spec m _ _ _ _ _ _ S.segs _ _ _ _ _ _ hc).2

theorem Inv.succ (hk : S.ok = true) {p : Pos0} (hc : closed S p = true) {s0 m} (h : Inv S p s0 m) :
    Inv S p s0 (m + 1) := by
  have hg := good_of_foll _ _ h.fol
  have hp : At p (m + 1) (Z S s0 (m + 1)) := by
    have := hg.2
    rw [finZ hc h.pos, ← Z_succ] at this
    simp only [Prod.mk.injEq] at this
    obtain ⟨h1, h2, h3, h4⟩ := this
    refine ⟨?_, ?_, h3, h4⟩
    · rw [h1, Int.natCast_add, Int.add_mul]; omega
    · rw [h2, Int.natCast_add, Int.add_mul]; omega
  have hf : foll (S.word (m + 1)) (Z S s0 (m + 1)) := by
    apply foll_of_good
    intro a c
    rw [evZ hc hp]
    change good _ (T S (m + 1) a c) = true
    by_cases he : T S (m + 1) a c = []
    · rw [he]; rfl
    · rw [h.col a c ⟨0, he⟩, partner hk]
      have := (hg.1 (S.fx a) (S.fy c)).1
      rwa [evZ hc h.pos] at this
  refine ⟨hp, hf, ?_⟩
  rintro a c ⟨k, hk'⟩
  have h1 := ((good_of_foll _ _ hf).1 a c).2
  rw [← Z_succ, evZ hc hp] at h1
  have h2 := (hg.1 (S.fx a) (S.fy c)).2
  rw [← Z_succ, evZ hc h.pos] at h2
  rw [h1, h2, h.col a c ⟨k + 1, by rw [show m + 1 + (k + 1) = m + 1 + 1 + k by omega]; exact hk'⟩]
  change par _ (T S (m + 1) a c) = par _ (T S m (S.fx a) (S.fy c))
  rw [partner hk]

/-! ## The window: a board is the bits of one natural number

Bit `64 + p` of the number is square `p`.  The low 64 bits have no meaning; the replay fills them with
changing values.  This is only for speed: the kernel hashes a big number by its low 64 bits, and
without this all boards of a replay get the same hash. -/
def idx (S : Shape) (a c : Int) : Nat := ((c + S.oy) * 256 + (a + 128)).toNat
def InW (S : Shape) (a c : Int) : Prop := -128 ≤ a ∧ a < 128 ∧ -(S.oy : Int) ≤ c ∧ c < S.H - S.oy
instance (S a c) : Decidable (InW S a c) := by unfold InW; infer_instance
def bd (S : Shape) (N : Nat) (a c : Int) : Bool := decide (InW S a c) && N.testBit (idx S a c + 64)

structure Rel (S : Shape) (N p d : Nat) (s : State) : Prop where
  b : ∀ a c, s.black a c = bd S N a c
  x : s.x = (p % 256 : Nat) - 128
  y : s.y = (p / 256 : Nat) - S.oy
  hd : d < 4
  dx : s.dx = hdx d
  dy : s.dy = hdy d

/-- flip bit `64 + p`, change the low bits -/
def flipN (N p : Nat) : Nat := Nat.xor (Nat.xor N (2 ^ (p + 64))) (p % 65536)
/-- set bit `64 + p`, change the low bits -/
def mark (v p : Nat) : Nat := Nat.xor (Nat.lor v (2 ^ (p + 64))) (p % 65536)
/-- index after one move with heading `d`; the four offsets +256, +1, -256, -1 are packed in one number -/
def nq (p d : Nat) : Nat := p + (Nat.shiftRight 273804428800 (10 * d)) % 1024 - 256
theorem low (p q : Nat) : (p % 65536).testBit (q + 64) = false := by
  apply Nat.testBit_lt_two_pow
  have h1 : p % 65536 < 2 ^ 16 := Nat.mod_lt _ (by decide)
  exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
theorem flipN_bit (N p q) : (flipN N p).testBit (q + 64) = (N.testBit (q + 64) ^^ decide (p = q)) := by
  rw [flipN, show Nat.xor (Nat.xor N (2 ^ (p + 64))) (p % 65536) = (N ^^^ 2 ^ (p + 64)) ^^^ (p % 65536) from rfl,
    Nat.testBit_xor, Nat.testBit_xor, low, Nat.testBit_two_pow, Bool.xor_false]
  congr 1
theorem mark_bit (v p q) : (mark v p).testBit (q + 64) = (v.testBit (q + 64) || decide (p = q)) := by
  rw [mark, show Nat.xor (Nat.lor v (2 ^ (p + 64))) (p % 65536) = (v ||| 2 ^ (p + 64)) ^^^ (p % 65536) from rfl,
    Nat.testBit_xor, Nat.testBit_or, low, Nat.testBit_two_pow, Bool.xor_false]
  congr 1

def inside (S : Shape) (p : Nat) : Bool :=
  Nat.ble 256 p && (Nat.ble (p + 257) (256 * S.H) && (Nat.ble 1 (p % 256) && Nat.ble (p % 256) 254))
theorem inside_iff {p} : inside S p = true → 256 ≤ p ∧ p + 257 ≤ 256 * S.H ∧ 1 ≤ p % 256 ∧ p % 256 ≤ 254 := by
  simp only [inside, Bool.and_eq_true, Nat.ble_eq]; exact id
theorem idx_self {p : Nat} : idx S ((p % 256 : Nat) - 128) ((p / 256 : Nat) - S.oy) = p := by
  unfold idx; omega

theorem Rel.inW {N p d s} (h : Rel S N p d s) (hp : inside S p = true) : InW S s.x s.y := by
  have := inside_iff hp
  rw [h.x, h.y]; unfold InW; omega
theorem Rel.read {N p d s} (h : Rel S N p d s) (hp : inside S p = true) : s.black s.x s.y = bit N (p + 64) := by
  have := h.inW hp
  rw [h.b, bd, decide_eq_true this, Bool.true_and, h.x, h.y, idx_self, bit_eq]

theorem Rel.step {N p d s} (h : Rel S N p d s) (hp : inside S p = true) :
    Rel S (flipN N p) (nq p (nd (bit N (p + 64)) d)) (nd (bit N (p + 64)) d) (step s) := by
  have hr := h.read hp
  have hi := inside_iff hp
  have hd := h.hd
  have hd4 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  have e0 : Nat.shiftRight 273804428800 (10 * 0) % 1024 = 512 := by decide
  have e1 : Nat.shiftRight 273804428800 (10 * 1) % 1024 = 257 := by decide
  have e2 : Nat.shiftRight 273804428800 (10 * 2) % 1024 = 0 := by decide
  have e3 : Nat.shiftRight 273804428800 (10 * 3) % 1024 = 255 := by decide
  refine ⟨fun a c => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hb := h.b a c
    show (if a = s.x ∧ c = s.y then !(s.black s.x s.y) else s.black a c) = _
    rw [bd] at hb ⊢
    rw [flipN_bit]
    by_cases hz : a = s.x ∧ c = s.y
    · rw [ite_eq_left hz, hr, bit_eq]
      have hw := h.inW hp
      obtain ⟨rfl, rfl⟩ := hz
      have he : idx S s.x s.y = p := by rw [h.x, h.y]; exact idx_self
      simp [hw, he]
    · rw [ite_eq_right hz, hb]
      by_cases hw : InW S a c
      · have : ¬ p = idx S a c := by
          intro he; apply hz; rw [h.x, h.y]; unfold idx at he; unfold InW at hw; omega
        simp [this]
      · simp [hw]
  all_goals
    try simp only [Langton.step, hr]
    try simp only [h.x, h.y, h.dx, h.dy]
    rcases hd4 with rfl | rfl | rfl | rfl <;> cases bit N (p + 64) <;>
      simp [nd, nq, hdx, hdy, e0, e1, e2, e3] <;> omega

/-! ## Replay of a word in the kernel -/
/-- follow the word `w`, recording the visited squares in `v` -/
noncomputable def simW (S : Shape) (w : List Bool) : Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool) → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool) → Bool)
    (fun N p d v k => k N p d v)
    (fun b _ ih N p d v k =>
      cond (inside S p && sameB (bit N (p + 64)) b)
        (force (nd b d) fun d' => force (nq p d') fun p' => force (flipN N p) fun N' =>
          force (mark v p) fun v' => ih N' p' d' v' k)
        false) w
theorem simW_cons (b w N p d v k) : simW S (b :: w) N p d v k =
    cond (inside S p && sameB (bit N (p + 64)) b)
      (force (nd b d) fun d' => force (nq p d') fun p' => force (flipN N p) fun N' =>
        force (mark v p) fun v' => simW S w N' p' d' v' k)
      false := rfl

theorem bd_lor {v p : Nat} {a c : Int} (h : bd S v a c = true) : bd S (mark v p) a c = true := by
  rw [bd, mark_bit]
  simp only [bd, Bool.and_eq_true] at h
  simp [h.1, h.2]

theorem simW_spec (k) (w : List Bool) : ∀ {N p d v s}, Rel S N p d s → simW S w N p d v k = true →
    foll w s ∧ ∃ N' p' d' v', Rel S N' p' d' (run w.length s) ∧ k N' p' d' v' = true
      ∧ (∀ a c, bd S v a c = true → bd S v' a c = true)
      ∧ ∀ a c, vl (evS w s) a c ≠ [] → bd S v' a c = true := by
  induction w with
  | nil => intro N p d v s h hk; exact ⟨trivial, N, p, d, v, h, hk, fun _ _ => id, fun _ _ h => (h rfl).elim⟩
  | cons b w ih =>
    intro N p d v s h hk
    rw [simW_cons] at hk
    simp only [force_eq] at hk
    cases hc : (inside S p && sameB (bit N (p + 64)) b)
    · rw [hc] at hk; cases hk
    · rw [hc] at hk
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hp, hb⟩ := hc
      obtain rfl := sameB_eq hb
      have hr := h.read hp
      obtain ⟨hf, N', p', d', v', h1, h2, h3, h4⟩ := ih (h.step hp) hk
      refine ⟨⟨hr, hf⟩, N', p', d', v', h1, h2, fun a c ha => h3 a c (bd_lor ha), fun a c ha => ?_⟩
      rw [evS_cons _ w s hr, vl_cons] at ha
      by_cases hz : s.x = a ∧ s.y = c
      · apply h3
        have hw := h.inW hp
        obtain ⟨rfl, rfl⟩ := hz
        have he : idx S s.x s.y = p := by rw [h.x, h.y]; exact idx_self
        rw [bd, he, mark_bit]
        simp [hw]
      · rw [ite_eq_right hz] at ha; exact h4 a c ha

/-- whoever stands at board `N`, square `p`, heading `d` makes the turns `w`, reaches
`N'`, `p'`, `d'`, and visits only squares recorded in `v'` -/
def Leg (S : Shape) (w : List Bool) (N p d v N' p' d' v' : Nat) : Prop :=
  ∀ s, Rel S N p d s → foll w s ∧ Rel S N' p' d' (run w.length s)
    ∧ (∀ a c, bd S v a c = true → bd S v' a c = true) ∧ ∀ a c, vl (evS w s) a c ≠ [] → bd S v' a c = true
theorem Leg.of_sim {w N p d v N' p' d' v'} (hk : simW S w N p d v (isAtV N' p' d' v') = true) :
    Leg S w N p d v N' p' d' v' := by
  intro s h
  obtain ⟨hf, N₁, p₁, d₁, v₁, hr, h1, h2, h3⟩ := simW_spec _ _ h hk
  simp only [isAtV, Bool.and_eq_true] at h1
  obtain rfl := Nat.eq_of_beq_eq_true h1.1
  obtain rfl := Nat.eq_of_beq_eq_true h1.2.1
  obtain rfl := Nat.eq_of_beq_eq_true h1.2.2.1
  obtain rfl := Nat.eq_of_beq_eq_true h1.2.2.2
  exact ⟨hf, hr, h2, h3⟩
theorem Leg.trans {w₁ w₂ N p d v N' p' d' v' M q e u} (h1 : Leg S w₁ N p d v N' p' d' v')
    (h2 : Leg S w₂ N' p' d' v' M q e u) : Leg S (w₁ ++ w₂) N p d v M q e u := by
  intro s h
  obtain ⟨f1, r1, m1, z1⟩ := h1 s h
  obtain ⟨f2, r2, m2, z2⟩ := h2 _ r1
  refine ⟨foll_append _ _ _ f1 f2, by rw [List.length_append, run_add]; exact r2,
    fun a c h => m2 a c (m1 a c h), fun a c h => ?_⟩
  rw [evS_append _ _ _ f1, vl_append] at h
  by_cases h' : vl (evS w₁ s) a c = []
  · rw [h', List.nil_append] at h; exact z2 a c h
  · exact m2 a c (z1 a c h')

/-- the same without the visited squares -/
def Go (S : Shape) (w : List Bool) (N p d N' p' d' : Nat) : Prop :=
  ∀ s, Rel S N p d s → foll w s ∧ Rel S N' p' d' (run w.length s)
def isAt' (N p d : Nat) (N' p' d' _v : Nat) : Bool := isAt N p d N' p' d'
theorem Go.of_sim {w N p d N' p' d'} (hk : simW S w N p d 0 (isAt' N' p' d') = true) :
    Go S w N p d N' p' d' := by
  intro s h
  obtain ⟨hf, N₁, p₁, d₁, v₁, hr, h1, -, -⟩ := simW_spec _ _ h hk
  simp only [isAt', isAt, Bool.and_eq_true] at h1
  obtain rfl := Nat.eq_of_beq_eq_true h1.1
  obtain rfl := Nat.eq_of_beq_eq_true h1.2.1
  obtain rfl := Nat.eq_of_beq_eq_true h1.2.2
  exact ⟨hf, hr⟩
theorem Go.trans {w₁ w₂ N p d N' p' d' M q e} (h1 : Go S w₁ N p d N' p' d') (h2 : Go S w₂ N' p' d' M q e) :
    Go S (w₁ ++ w₂) N p d M q e := by
  intro s h
  obtain ⟨f1, r1⟩ := h1 s h
  obtain ⟨f2, r2⟩ := h2 _ r1
  exact ⟨foll_append _ _ _ f1 f2, by rw [List.length_append, run_add]; exact r2⟩

/-! ## The board after double lap 0 is the folded board, where it matters -/
/-- the partners of `(a, c)` on all earlier double laps are never visited -/
def orb (S : Shape) (v : Nat) : Nat → Int → Int → Bool
  | 0, _, _ => false
  | n + 1, a, c => !bd S v (S.fx a) (S.fy c) && ((S.fx a == a && S.fy c == c) || orb S v n (S.fx a) (S.fy c))
def it (f : Int → Int) : Nat → Int → Int
  | 0, a => a
  | n + 1, a => it f n (f a)
theorem it_fix {f a} (h : f a = a) : ∀ k, it f k a = a
  | 0 => rfl
  | k + 1 => by rw [it, h]; exact it_fix h k
theorem orb_spec (v n) : ∀ a c, orb S v n a c = true →
    ∀ k, bd S v (it S.fx (k + 1) a) (it S.fy (k + 1) c) = false := by
  induction n with
  | zero => intro a c h; cases h
  | succ n ih =>
    intro a c h k
    simp only [orb, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    rcases h.2 with h2 | h2
    · have := h.1
      rw [it_fix h2.1, it_fix h2.2]; rwa [h2.1, h2.2] at this
    · cases k with
      | zero => exact h.1
      | succ k => exact ih _ _ h2 k
theorem T_iter (hk : S.ok = true) (k : Nat) : ∀ a c, T S k a c = T S 0 (it S.fx k a) (it S.fy k c) := by
  induction k with
  | zero => intro a c; rfl
  | succ k ih => intro a c; rw [partner hk, ih]; rfl

/-- columns `i0 - 132, ..., i0 - 132 + n - 1`: the new colour equals the partner's old colour,
or no later double lap ever comes back to the square -/
def chkC (S : Shape) (S0 S1 v i0 n : Nat) : Bool :=
  (List.range n).all fun i => (List.range (S.H + 8)).all fun j =>
    (bd S S1 (((i0 + i : Nat) : Int) - 132) ((j : Int) - S.oy - 4)
        == bd S S0 (S.fx (((i0 + i : Nat) : Int) - 132)) (S.fy ((j : Int) - S.oy - 4)))
      || orb S v 60 (((i0 + i : Nat) : Int) - 132) ((j : Int) - S.oy - 4)
theorem bd_out {N : Nat} {a c : Int} (h : ¬ InW S a c) : bd S N a c = false := by simp [bd, h]
theorem chkC_spec {S0 S1 v} (h : ∀ q, q < 8 → chkC S S0 S1 v (33 * q) 33 = true) (a c : Int) :
    bd S S1 a c = bd S S0 (S.fx a) (S.fy c) ∨
      ∀ k, bd S v (it S.fx (k + 1) a) (it S.fy (k + 1) c) = false := by
  by_cases hw : -132 ≤ a ∧ a < 132 ∧ -(S.oy : Int) - 4 ≤ c ∧ c < S.H - S.oy + 4
  · have h0 := h ((a + 132).toNat / 33) (by omega)
    have h1 := List.all_eq_true.1 h0 ((a + 132).toNat % 33) (List.mem_range.2 (by omega))
    have h2 := List.all_eq_true.1 h1 (c + S.oy + 4).toNat (List.mem_range.2 (by omega))
    rw [show ((33 * ((a + 132).toNat / 33) + (a + 132).toNat % 33 : Nat) : Int) - 132 = a by omega,
      show (((c + S.oy + 4).toNat : Nat) : Int) - S.oy - 4 = c by omega] at h2
    simp only [Bool.or_eq_true, beq_iff_eq] at h2
    rcases h2 with h2 | h2
    · exact .inl h2
    · exact .inr (orb_spec _ _ _ _ h2)
  · left
    rw [bd_out (by unfold InW; omega), bd_out]
    unfold Shape.fx Shape.fy fo InW
    (repeat' split) <;> omega

def pack (S : Shape) : List (Int × Int) → Nat
  | [] => 0
  | z :: l => mark (pack S l) (idx S z.1 z.2)
theorem pack_spec (l : List (Int × Int)) (h : l.all (fun z => decide (InW S z.1 z.2)) = true) (a c : Int) :
    l.contains (a, c) = bd S (pack S l) a c := by
  induction l with
  | nil => simp [pack, bd]
  | cons z l ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := ih h.2
    rw [List.contains_cons, ih, pack, bd, bd, mark_bit]
    by_cases hw : InW S a c
    · by_cases he : (a, c) = z
      · subst he; simp [hw]
      · have : ¬ idx S z.1 z.2 = idx S a c := by
          intro h'; apply he; unfold idx at h'
          have h1 := h.1
          unfold InW at h1 hw
          have : a = z.1 ∧ c = z.2 := by omega
          rw [this.1, this.2]
        have hb : ((a, c) == z) = false := by simpa using he
        simp [hw, this, hb]
    · have hb : ((a, c) == z) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; rintro rfl; exact hw h.1
      simp [hw, hb]

/-- the list is increasing, column by column -/
def inc : List (Int × Int) → Bool
  | z :: z' :: l => decide (z.1 < z'.1 ∨ z.1 = z'.1 ∧ z.2 < z'.2) && inc (z' :: l)
  | _ => true
theorem inc_lt : ∀ (l : List (Int × Int)) (z), inc (z :: l) = true → ∀ u ∈ l, z.1 < u.1 ∨ z.1 = u.1 ∧ z.2 < u.2
  | [], _, _, _, hu => by cases hu
  | z' :: l, z, h, u, hu => by
    simp only [inc, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h.1
    · have := inc_lt l z' h.2 u hu; omega
theorem nodup_of_inc : ∀ {l : List (Int × Int)}, inc l = true → l.Nodup
  | [], _ => List.nodup_nil
  | z :: l, h => by
    refine List.nodup_cons.2 ⟨fun hm => ?_, nodup_of_inc ?_⟩
    · have := inc_lt l z h z hm; omega
    · cases l with
      | nil => rfl
      | cons z' l => simp only [inc, Bool.and_eq_true] at h; exact h.2

/-- all checks together: the ant follows the predicted word on every double lap -/
theorem all_laps (hk : S.ok = true) {p : Pos0} (hc : closed S p = true) {s0 : State}
    {N q d N' q' d' v : Nat} (h0 : Rel S N q d s0)
    (hp : (q % 256 : Nat) - 128 = p.x ∧ (q / 256 : Nat) - S.oy = p.y ∧ hdx d = p.dx ∧ hdy d = p.dy)
    (hl : Leg S (S.word 0) N q d 0 N' q' d' v)
    (hb : ∀ i, i < 8 → chkC S N N' v (33 * i) 33 = true) : ∀ m, Inv S p s0 m
  | 0 => by
    have h1 : At p 0 s0 := ⟨by rw [h0.x, hp.1]; simp, by rw [h0.y, hp.2.1]; simp,
      by rw [h0.dx, hp.2.2.1], by rw [h0.dy, hp.2.2.2]⟩
    obtain ⟨hf, hS', _, hv⟩ := hl _ h0
    refine ⟨h1, hf, ?_⟩
    rintro a c ⟨k, hT⟩
    rw [Z_succ]
    show (run (S.word 0).length s0).black a c = s0.black _ _
    rw [hS'.b, h0.b]
    rcases chkC_spec hb a c with h2 | h2
    · exact h2
    · exfalso
      rw [T_iter hk, show 0 + 1 + k = k + 1 by omega] at hT
      have := hv (it S.fx (k + 1) a) (it S.fy (k + 1) c) (by rw [evZ hc h1]; exact hT)
      rw [h2 k] at this; cases this
  | m + 1 => (all_laps hk hc h0 hp hl hb m).succ hk hc

/-! ## The corner words -/
def rep (X : List Bool) : Nat → List Bool
  | 0 => []
  | n + 1 => X ++ rep X n
/-- the 27-step concave corner -/
def C : List Bool :=
  [L,L,L,L,R,R,R,R,L,R,L,L,L,L,R,L,R,R,R,R,L,L,L,L,R,L,R]
/-- the 30-step piece that lengthens concave corners: `Q ++ C`, `Q ++ (Q ++ C)`, ... -/
def Q : List Bool :=
  [L,R,R,L,R,R,R,R,L,L,L,L,R,L,R,R,R,R,L,R,R,R,R,L,L,L,L,R,L,R]
/-- convex corners: `K j` has `213 + 30 j` steps -/
def K (j : Nat) : List Bool :=
  [R,R,R,L,R,L,L,L,L,R,R,R,R,L,R,R,R,R,L,R,L,L,R,R,R,R,L,L,R,L,R,L,R,L,R,L,R,L,R,R,L,R,R,L,L,L,L,R,R,L,
   L,L,L,R,R,L,R,R,R,R,L,R,R,R,R,L,L,L,L,R,L,R,R,L,L,R,L,R,R,L,L,L,L,R,R,L,L,L,L,R,R,L,R,R,R,R,L,R,L,R,
   R,L,L,R,L,R,L,L,R,R,R,R,L,L,R,L,L,R,R,R,R,L,L,R,R,R,R,L,L,R,L,R,R,R,R,L,R,L,L,L,L,R,R,R] ++
  (rep [R,L,R,R,L,R,R,R,R,L,L,L,L,R,L,R,R,R,R,L,R,R,R,R,L,L,L,L,R,L] j ++
  [R,R,R,R,L,R,L,L,R,R,L,R,L,L,R,R,L,L,L,L,R,R,L,L,R,L,R,R,R,R,L,R,L,L,R,R,L,L,R,R,L,R,L,L,R,R,R,R,L,L,
   R,L,R,R,L,L,R,L,R,R,R,R,L,L,L,L,R,L,R])

/-! ## Growing walls are not periodic -/
/-- A sequence that contains `V^M c` with `M` as large as we like is not eventually periodic,
if `c` differs from `V` at place 15 (`V` has a left turn there). -/
theorem not_periodic (τ : Nat → Bool) (c : List Bool) (hc : c[15]? = some R) (P : Nat) (hP : 0 < P)
    (h0 : ∀ N, ∃ (T M : Nat) (rest : List Bool), N ≤ T ∧ N ≤ M ∧
      ∀ i (hi : i < (reps M ++ (c ++ rest)).length), τ (T + i) = (reps M ++ (c ++ rest))[i]) :
    ¬ ∃ N, ∀ t, N ≤ t → τ (t + P) = τ t := by
  rintro ⟨N, h⟩
  have h32 : ∀ q t, N ≤ t → τ (t + q * P) = τ t := by
    intro q
    induction q with
    | zero => intro t _; simp
    | succ q ih => intro t ht; rw [Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih t ht]
  obtain ⟨T, M, rest, hT, hM, hw⟩ := h0 (N + P)
  have hlen : (reps M ++ (c ++ rest)).length = 32 * M + (c.length + rest.length) := by
    rw [List.length_append, reps_length, List.length_append]
  have hc0 : 15 < c.length := by
    rcases Nat.lt_or_ge 15 c.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hc; cases hc
  have h1 := hw (32 * (M - P) + 15) (by omega)
  have h2 := hw (32 * M + 15) (by omega)
  have e1 : (reps M ++ (c ++ rest))[32 * (M - P) + 15]? = V[15]? := reps_get _ _ _ _ (by omega) (by decide)
  have e2 : (reps M ++ (c ++ rest))[32 * M + 15]? = some R := by
    rw [List.getElem?_append_right (by rw [reps_length]; omega), reps_length,
      show 32 * M + 15 - 32 * M = 15 by omega, List.getElem?_append_left hc0, hc]
  have h3 := h32 32 (T + (32 * (M - P) + 15)) (by omega)
  rw [show T + (32 * (M - P) + 15) + 32 * P = T + (32 * M + 15) by omega, h1, h2] at h3
  rw [List.getElem?_eq_getElem (by rw [hlen]; omega)] at e1
  rw [List.getElem?_eq_getElem (by rw [hlen]; omega)] at e2
  rw [h3, e1] at e2
  exact absurd e2 (by decide)

/-! ## A spiral given lap by lap -/
/-- the time when lap `k` begins -/
def time (lap : Nat → List Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => time lap k + (lap k).length
/-- the laps `i, ..., i + n - 1`, one after the other -/
def laps (lap : Nat → List Bool) (i : Nat) : Nat → List Bool
  | 0 => []
  | n + 1 => laps lap i n ++ lap (i + n)
theorem laps_add (lap i m) : ∀ n, laps lap i (m + n) = laps lap i m ++ laps lap (i + m) n
  | 0 => by simp [laps]
  | n + 1 => by
    rw [← Nat.add_assoc, laps, laps, laps_add lap i m n, List.append_assoc, Nat.add_assoc i m n]
theorem laps_length (lap) : ∀ k, (laps lap 0 k).length = time lap k
  | 0 => rfl
  | k + 1 => by rw [laps, List.length_append, laps_length lap k, time, Nat.zero_add]
theorem foll_split (u v) : ∀ s, foll (u ++ v) s → foll u s ∧ foll v (run u.length s) := by
  induction u with
  | nil => intro s h; exact ⟨trivial, h⟩
  | cons b u ih => intro s h; have := ih _ h.2; exact ⟨⟨h.1, this.1⟩, this.2⟩

/-- The first `k0` laps are replayed; from then on two laps are one double lap of `S`. -/
theorem follows (hk : S.ok = true) {p : Pos0} (hc : closed S p = true) {lap : Nat → List Bool} {k0 : Nat}
    (hw : ∀ m, S.word m = lap (k0 + 2 * m) ++ lap (k0 + 2 * m + 1))
    {s0 : State} {M r e N q d N' q' d' v : Nat} (h0 : Rel S M r e s0) (hf : Go S (laps lap 0 k0) M r e N q d)
    (hp : (q % 256 : Nat) - 128 = p.x ∧ (q / 256 : Nat) - S.oy = p.y ∧ hdx d = p.dx ∧ hdy d = p.dy)
    (hl : Leg S (laps lap k0 2) N q d 0 N' q' d' v)
    (hb : ∀ i, i < 8 → chkC S N N' v (33 * i) 33 = true) (k : Nat) : foll (lap k) (run (time lap k) s0) := by
  obtain ⟨f1, r1⟩ := hf _ h0
  rw [laps_length] at r1
  have hl' : Leg S (S.word 0) N q d 0 N' q' d' v := by
    have : S.word 0 = laps lap k0 2 := by rw [hw]; simp [laps]
    rw [this]; exact hl
  have inv := all_laps hk hc r1 hp hl' hb
  by_cases h : k < k0
  · have e1 : k0 = k + (1 + (k0 - k - 1)) := by omega
    rw [e1, laps_add, laps_add] at f1
    have f2 := (foll_split _ _ _ (foll_split _ _ _ f1).2).1
    rw [laps_length] at f2
    simpa [laps] using f2
  · have ht : ∀ m, time lap (k0 + 2 * m) = time lap k0 + tm S m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        have e1 : time lap (k0 + 2 * (m + 1)) =
          time lap (k0 + 2 * m) + (lap (k0 + 2 * m)).length + (lap (k0 + 2 * m + 1)).length := rfl
        have e2 : tm S (m + 1) = tm S m + (S.word m).length := rfl
        rw [e1, e2, ih, hw, List.length_append]; omega
    have h1 := (inv ((k - k0) / 2)).fol
    rw [hw, Z, ← run_add, ← ht] at h1
    have h1 := foll_split _ _ _ h1
    rcases (by omega : k = k0 + 2 * ((k - k0) / 2) ∨ k = k0 + 2 * ((k - k0) / 2) + 1) with e | e
    · rw [← e] at h1; exact h1.1
    · rw [← run_add] at h1; rw [e]; exact h1.2

/-- the turn made at time `t`: `true` is left (black square), `false` is right (white square) -/
def turnOf (s0 : State) (t : Nat) : Bool := (run t s0).black (run t s0).x (run t s0).y
theorem time_ge {lap : Nat → List Bool} (h : ∀ k, 0 < (lap k).length) : ∀ k, k ≤ time lap k
  | 0 => Nat.zero_le _
  | k + 1 => by have := time_ge h k; have := h k; rw [time]; omega
/-- a spiral with a growing wall is not periodic -/
theorem spiral_not_periodic {lap : Nat → List Bool} {s0 : State} (hf : ∀ k, foll (lap k) (run (time lap k) s0))
    (a : Nat) (c : List Bool) (hc : c[15]? = some R) (hh : ∀ k, ∃ rest, lap k = reps (a + k) ++ (c ++ rest))
    (P : Nat) (hP : 0 < P) : ¬ ∃ N, ∀ t, N ≤ t → turnOf s0 (t + P) = turnOf s0 t := by
  apply not_periodic (turnOf s0) c hc P hP
  intro N
  have hpos : ∀ k, 0 < (lap k).length := by
    intro k
    obtain ⟨rest, h⟩ := hh k
    cases c with
    | nil => cases hc
    | cons b c => rw [h]; simp only [List.length_append, List.length_cons]; omega
  obtain ⟨rest, h⟩ := hh N
  refine ⟨time lap N, a + N, rest, time_ge hpos N, by omega, ?_⟩
  rw [← h]; intro i hi
  have := foll_get _ _ (hf N) i hi
  rwa [← run_add] at this
theorem reps_add (m : Nat) : ∀ n, reps (m + n) = reps m ++ reps n := by
  induction m with
  | zero => intro n; rw [Nat.zero_add]; rfl
  | succ m ih => intro n; rw [Nat.succ_add]; simp only [reps, ih, List.append_assoc]
/-- two halves of a wall -/
theorem halves {a b n : Nat} (h : a + b = n) (X : List Bool) : reps a ++ (reps b ++ X) = reps n ++ X := by
  rw [← List.append_assoc, ← reps_add, h]

end LSpiral
