import JointChainTheory
/-
Five lines at once, boards, and the kernel replay. See `JointChainTheory`.
Core library only, no `native_decide`.
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace JointChain
open Langton

/-- two vertical lines (periods 4 and 8) and three horizontal lines (periods 4, `p2`, 4) -/
structure Fam where
  x1 : Int
  x2 : Int
  y1 : Int
  y2 : Int
  p2 : Int
  y3 : Int
def Fam.Ok (F : Fam) : Prop := F.x1 ≤ F.x2 - 8 ∧ F.y1 ≤ F.y2 - F.p2 ∧ F.y2 ≤ F.y3 - 4 ∧ F.y1 ≤ F.y3 - 4 ∧ P3 F.p2
/-- numbers of inserted periods -/
structure Par where
  a1 : Nat
  a2 : Nat
  b1 : Nat
  b2 : Nat
  b3 : Nat
def GX (F : Fam) (K : Par) (a : Int) : Int := g F.x2 8 K.a2 (g F.x1 4 K.a1 a)
def GY (F : Fam) (K : Par) (b : Int) : Int := g F.y3 4 K.b3 (g F.y2 F.p2 K.b2 (g F.y1 4 K.b1 b))
def full (F : Fam) (K : Par) (i : It) : It :=
  insX 4 K.a1 It.a1 (insX 8 K.a2 It.a2 (insY 4 K.b1 It.b1 (insY F.p2 K.b2 It.b2 (insY 4 K.b3 It.b3 i))))

structure ItOK (F : Fam) (i : It) : Prop where
  W : i.W.ok = true
  N : 1 ≤ i.N
  x1 : IsX F.x1 4 It.a1 i
  x2 : IsX F.x2 8 It.a2 i
  y1 : IsY F.y1 4 It.b1 i
  y2 : IsY F.y2 F.p2 It.b2 i
  y3 : IsY F.y3 4 It.b3 i
  cx : i.a1.cross = true → i.a2 = .below
  cy : i.b1.cross = true → i.b2 = .below ∧ i.b3 = .below
  cz : i.b2.cross = true → i.b3 = .below

theorem p4 : P3 4 := .inl rfl
theorem p8 : P3 8 := .inr (.inl rfl)

theorem iN_pos {k cl N} (h : 1 ≤ N) : 1 ≤ iN k cl N := by unfold iN; split <;> omega
theorem IsY.higher {c p c' p' : Int} (hp : P3 p) (hp' : P3 p') {s s' : It → Cl} {i : It} (k : Nat) (hW : i.W.ok = true)
    (hN : 1 ≤ i.N) (h : IsY c p s i) (h' : IsY c' p' s' i) (hc : c ≤ c' - p') (hx : (s i).cross = true → s' i = .below)
    (hs : s (insY p' k s' i) = s i) : IsY c p s (insY p' k s' i) := by
  refine ⟨?_, ?_⟩
  · rw [hs]; exact Is.higher hp hp' k (Wd.le hW).2 hN h.1 h'.1 hc hx
  · rw [hs]; exact h.2
theorem IsX.higher {c p c' p' : Int} (hp : P3 p) (hp' : P3 p') {s s' : It → Cl} {i : It} (k : Nat) (hW : i.W.ok = true)
    (hN : 1 ≤ i.N) (h : IsX c p s i) (h' : IsX c' p' s' i) (hc : c ≤ c' - p') (hx : (s i).cross = true → s' i = .below)
    (hs : s (insX p' k s' i) = s i) : IsX c p s (insX p' k s' i) := by
  refine ⟨?_, ?_⟩
  · rw [hs]; exact Is.higher hp hp' k (Wd.le hW).1 hN h.1 h'.1 hc hx
  · rw [hs]; exact h.2
theorem IsX.perpY {c p c' p' : Int} (hp : P3 p) {s s' : It → Cl} {i : It} (k : Nat)
    (hN : 1 ≤ i.N) (h : IsX c p s i) (h' : IsY c' p' s' i) (hs : s (insY p' k s' i) = s i) : IsX c p s (insY p' k s' i) := by
  refine ⟨?_, ?_⟩
  · rw [hs]
    refine Is.perp hp hN h.1 ?_
    cases hc : (s' i).cross
    · left; simp [insY, iN, hc]
    · exact .inr (h'.2 hc).1
  · rw [hs]; exact h.2

/-- the facts about one piece that are needed while the five insertions are made one after the other -/
theorem steps {F : Fam} (hF : F.Ok) (K : Par) {i : It} (h : ItOK F i) :
    let i3 := insY 4 K.b3 It.b3 i
    let i2 := insY F.p2 K.b2 It.b2 i3
    let i1 := insY 4 K.b1 It.b1 i2
    IsY F.y2 F.p2 It.b2 i3 ∧ IsY F.y1 4 It.b1 i2 ∧ IsX F.x2 8 It.a2 i1 ∧ IsX F.x1 4 It.a1 (insX 8 K.a2 It.a2 i1) := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := hF
  have n3 : 1 ≤ (insY 4 K.b3 It.b3 i).N := iN_pos h.N
  have n2 : 1 ≤ (insY F.p2 K.b2 It.b2 (insY 4 K.b3 It.b3 i)).N := iN_pos n3
  have n1 : 1 ≤ (insY 4 K.b1 It.b1 (insY F.p2 K.b2 It.b2 (insY 4 K.b3 It.b3 i))).N := iN_pos n2
  have a2 : IsY F.y2 F.p2 It.b2 (insY 4 K.b3 It.b3 i) := IsY.higher f5 p4 _ h.W h.N h.y2 h.y3 f3 h.cz rfl
  have a1 : IsY F.y1 4 It.b1 (insY 4 K.b3 It.b3 i) :=
    IsY.higher p4 p4 _ h.W h.N h.y1 h.y3 f4 (fun c => (h.cy c).2) rfl
  have b1 : IsY F.y1 4 It.b1 (insY F.p2 K.b2 It.b2 (insY 4 K.b3 It.b3 i)) :=
    IsY.higher p4 f5 _ h.W n3 a1 a2 f2 (fun c => (h.cy c).1) rfl
  have x (c p sel) (hp : P3 p) (hh : IsX c p sel i) (hs : ∀ p k s i, sel (insY p k s i) = sel i) :
      IsX c p sel (insY 4 K.b1 It.b1 (insY F.p2 K.b2 It.b2 (insY 4 K.b3 It.b3 i))) :=
    IsX.perpY hp _ n2 (IsX.perpY hp _ n3 (IsX.perpY hp _ h.N hh h.y3 (hs ..)) a2 (hs ..)) b1 (hs ..)
  have x2 := x _ _ It.a2 p8 h.x2 (fun _ _ _ _ => rfl)
  exact ⟨a2, b1, x2, IsX.higher p4 p8 _ h.W n1 (x _ _ It.a1 p4 h.x1 (fun _ _ _ _ => rfl)) x2 f1 h.cx rfl⟩

theorem vl_full {F : Fam} (hF : F.Ok) (K : Par) {i : It} (h : ItOK F i) (a b : Int) :
    vl (full F K i).E a b = vl i.E (GX F K a) (GY F K b) := by
  obtain ⟨s2, s1, t2, t1⟩ := steps hF K h
  have f5 := hF.2.2.2.2
  unfold full GX GY
  rw [vl_insX p4 K.a1 It.a1 (by exact h.W) t1, vl_insX p8 K.a2 It.a2 (by exact h.W) t2,
    vl_insY p4 K.b1 It.b1 (by exact h.W) s1, vl_insY f5 K.b2 It.b2 (by exact h.W) s2, vl_insY p4 K.b3 It.b3 h.W h.y3]
theorem vl_evs {F : Fam} (hF : F.Ok) (K : Par) (l : List It) (h : ∀ i ∈ l, ItOK F i) (a b : Int) :
    vl (evs (l.map (full F K))) a b = vl (evs l) (GX F K a) (GY F K b) := by
  simp only [evs, vl_flatMap, List.flatMap_map]
  exact flatMap_congr' _ _ _ fun i hi => vl_full hF K (h i hi) a b

theorem flags_map (sel : It → Cl) (f : It → It) (hs : ∀ i, sel (f i) = sel i) : ∀ (l : List It) {a b : Bool},
    Flags sel l a b → Flags sel (l.map f) a b
  | [], _, _, h => h
  | i :: l, a, b, h => by
    simp only [List.map_cons, Flags, hs]
    exact ⟨h.1, flags_map sel f hs l h.2⟩

/-- the beginning and the end lie above `x1`, `x2`, `y1` and below `y2`, `y3` -/
structure FlagsOK (l : List It) : Prop where
  a1 : Flags It.a1 l true true
  a2 : Flags It.a2 l true true
  b1 : Flags It.b1 l true true
  b2 : Flags It.b2 l false false
  b3 : Flags It.b3 l false false
def sX (K : Par) : Int := K.a2 * 8 + K.a1 * 4
def sY (K : Par) : Int := K.b1 * 4

theorem chained_full {F : Fam} (hF : F.Ok) (K : Par) {l : List It} (h : ∀ i ∈ l, ItOK F i) {q e : Q}
    (hc : Chained l q e) (hf : FlagsOK l) :
    Chained (l.map (full F K)) (q.1 + sX K, q.2.1 + sY K, q.2.2) (e.1 + sX K, e.2.1 + sY K, e.2.2) := by
  have f5 := hF.2.2.2.2
  have c3 := chained_insY p4 K.b3 It.b3 l q e _ _ (fun i hi => (h i hi).y3) hc hf.b3
  have c2 := chained_insY f5 K.b2 It.b2 _ _ _ _ _ (by
    intro j hj; obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj; exact (steps hF K (h i hi)).1) c3 (flags_map _ _ (by intro i; rfl) _ hf.b2)
  have c1 := chained_insY p4 K.b1 It.b1 _ _ _ _ _ (by
    intro j hj; rw [List.map_map] at hj; obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj; exact (steps hF K (h i hi)).2.1) c2
      (flags_map _ _ (by intro i; rfl) _ (flags_map _ _ (by intro i; rfl) _ hf.b1))
  have d2 := chained_insX p8 K.a2 It.a2 _ _ _ _ _ (by
    intro j hj; rw [List.map_map, List.map_map] at hj; obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
    exact (steps hF K (h i hi)).2.2.1) c1
      (flags_map _ _ (by intro i; rfl) _ (flags_map _ _ (by intro i; rfl) _ (flags_map _ _ (by intro i; rfl) _ hf.a2)))
  have d1 := chained_insX p4 K.a1 It.a1 _ _ _ _ _ (by
    intro j hj; rw [List.map_map, List.map_map, List.map_map] at hj; obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
    exact (steps hF K (h i hi)).2.2.2) d2
      (flags_map _ _ (by intro i; rfl) _ (flags_map _ _ (by intro i; rfl) _ (flags_map _ _ (by intro i; rfl) _
        (flags_map _ _ (by intro i; rfl) _ hf.a1))))
  rw [List.map_map, List.map_map, List.map_map, List.map_map] at d1
  simp only [up, ite_true, Bool.false_eq_true, ite_false, Int.add_zero, Int.add_assoc] at d1
  exact d1

/-! ## Boards -/
def pos (s : State) : Q := (s.x, s.y, s.dx, s.dy)
theorem vl_shift (l : List Ev) (u v a b : Int) : vl (l.map (sh u v)) (a + u) (b + v) = vl l a b := by
  have := vl_congr l u v 0 0 (a + u) (b + v) a b (fun e _ => by constructor <;> (rintro ⟨h1, h2⟩; constructor <;> omega))
  rw [this]; congr 1
  have : sh 0 0 = id := by funext e; simp [sh]
  rw [this, List.map_id]

/-- The main step. `s` is a verified base run, `t` a longer board (moved by `(ox, oy)`) that has the
colours of the base board at all squares that will be visited. -/
theorem stretch {F : Fam} (hF : F.Ok) (K : Par) {l : List It} (h : ∀ i ∈ l, ItOK F i) {q e : Q}
    (hc : Chained l q e) (hf : FlagsOK l) {s t : State} (hs : foll (words l) s) (ps : pos s = q) (ox oy : Int)
    (pt : pos t = (q.1 + sX K + ox, q.2.1 + sY K + oy, q.2.2))
    (hb : ∀ a b, vl (evs l) (GX F K a) (GY F K b) ≠ [] → t.black (a + ox) (b + oy) = s.black (GX F K a) (GY F K b)) :
    let W := words (l.map (full F K))
    foll W t ∧ pos (run W.length t) = (e.1 + sX K + ox, e.2.1 + sY K + oy, e.2.2) ∧
    ∀ a b, (t.black (a + ox) (b + oy) = s.black (GX F K a) (GY F K b) →
        (run W.length t).black (a + ox) (b + oy) = (run (words l).length s).black (GX F K a) (GY F K b)) ∧
      (vl (evs l) (GX F K a) (GY F K b) = [] → (run W.length t).black (a + ox) (b + oy) = t.black (a + ox) (b + oy)) := by
  intro W
  have hW : ∀ i ∈ l, i.W.ok = true := fun i hi => (h i hi).W
  have hW' : ∀ i ∈ l.map (full F K), i.W.ok = true := by
    intro j hj; obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj; exact hW i hi
  have h1 := chained_ev l q e hW hc
  have h2 := chained_ev _ _ _ hW' (chained_full hF K h hc hf)
  have es : evS (words l) s = evs l := by
    rw [← h1.1, ← ps]; rfl
  have et : evS W t = (evs (l.map (full F K))).map (sh ox oy) := by
    rw [← h2.1, ← ev_shift]
    have p := pt; simp only [pos, Prod.mk.injEq] at p
    rw [evS, p.1, p.2.1, show t.dx = q.2.2.1 from congrArg Prod.fst p.2.2, show t.dy = q.2.2.2 from congrArg Prod.snd p.2.2]
  have ft : finS W t = (e.1 + sX K + ox, e.2.1 + sY K + oy, e.2.2) := by
    have := fin_shift W (q.1 + sX K) (q.2.1 + sY K) q.2.2.1 q.2.2.2 ox oy
    rw [h2.2] at this
    have p := pt; simp only [pos, Prod.mk.injEq] at p
    rw [finS, p.1, p.2.1, show t.dx = q.2.2.1 from congrArg Prod.fst p.2.2, show t.dy = q.2.2.2 from congrArg Prod.snd p.2.2, this]
  have hv : ∀ a b, vl (evS W t) (a + ox) (b + oy) = vl (evs l) (GX F K a) (GY F K b) := by
    intro a b; rw [et, vl_shift, vl_evs hF K l h]
  have gs := good_of_foll _ _ hs
  rw [es] at gs
  have hft : foll W t := by
    apply foll_of_good
    intro a b
    have := hv (a - ox) (b - oy)
    rw [show a - ox + ox = a by omega, show b - oy + oy = b by omega] at this
    rw [this]
    by_cases hz : vl (evs l) (GX F K (a - ox)) (GY F K (b - oy)) = []
    · rw [hz]; rfl
    · have hb := hb _ _ hz
      rw [show a - ox + ox = a by omega, show b - oy + oy = b by omega] at hb
      rw [hb]; exact (gs.1 _ _).1
  have gt := good_of_foll _ _ hft
  refine ⟨hft, gt.2.trans ft, fun a b => ⟨fun hh => ?_, fun hh => ?_⟩⟩
  · rw [(gt.1 _ _).2, hv, hh, (gs.1 _ _).2]
  · rw [(gt.1 _ _).2, hv, hh]; rfl

/-! ## The checks as programs -/
def isb (c p : Int) (cl : Cl) (s u : Int) (N : Nat) (lo hi : Int) : Bool :=
  match cl with
  | .below => decide (s + hi < c - p) && decide (s + ((N : Int) - 1) * u + hi < c - p)
  | .above => decide (c ≤ s + lo) && decide (c ≤ s + ((N : Int) - 1) * u + lo)
  | .up => decide (u = p) && (decide (s + hi < c) && decide (c ≤ s + lo + N * p))
  | .down => decide (u = -p) && (decide (c - p ≤ s + lo) && decide (s + hi - N * p < c - p))
theorem between {u : Int} {j N : Nat} (h : j < N) : (0 ≤ j * u ∧ j * u ≤ ((N : Int) - 1) * u) ∨ (((N : Int) - 1) * u ≤ j * u ∧ j * u ≤ 0) := by
  rcases Int.le_total 0 u with hu | hu
  · exact .inl ⟨Int.mul_nonneg (by omega) hu, Int.mul_le_mul_of_nonneg_right (by omega) hu⟩
  · exact .inr ⟨Int.mul_le_mul_of_nonpos_right (by omega) hu, Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hu⟩
theorem isb_spec {c p cl s u N lo hi} (h : isb c p cl s u N lo hi = true) : Is c p cl s u N lo hi := by
  cases cl <;> simp only [isb, Bool.and_eq_true, decide_eq_true_eq] at h
  · intro j hj; rcases between (u := u) hj with a | a <;> omega
  · intro j hj; rcases between (u := u) hj with a | a <;> omega
  · exact h
  · exact h
def same (i : It) : Bool := decide (i.W.ex = i.W.dx) && decide (i.W.ey = i.W.dy)
def itb (F : Fam) (i : It) : Bool :=
  i.W.ok && (Nat.ble 1 i.N &&
  (isb F.x1 4 i.a1 i.x i.W.ux i.N i.W.xl i.W.xh && (isb F.x2 8 i.a2 i.x i.W.ux i.N i.W.xl i.W.xh &&
  (isb F.y1 4 i.b1 i.y i.W.uy i.N i.W.yl i.W.yh && (isb F.y2 F.p2 i.b2 i.y i.W.uy i.N i.W.yl i.W.yh &&
  (isb F.y3 4 i.b3 i.y i.W.uy i.N i.W.yl i.W.yh &&
  ((!(i.a1.cross || i.a2.cross) || (decide (i.W.uy = 0) && same i)) &&
  ((!(i.b1.cross || (i.b2.cross || i.b3.cross)) || (decide (i.W.ux = 0) && same i)) &&
  ((!i.a1.cross || decide (i.a2 = .below)) && ((!i.b1.cross || (decide (i.b2 = .below) && decide (i.b3 = .below))) &&
  (!i.b2.cross || decide (i.b3 = .below))))))))))))
theorem itb_spec {F i} (h : itb F i = true) : ItOK F i := by
  simp only [itb, same, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, Nat.ble_eq, Bool.or_eq_false_iff] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  have x : ∀ c : Cl, c.cross = true → ¬ c.cross = false := fun c a b => by rw [a] at b; cases b
  refine ⟨h0, h1, ⟨isb_spec h2, fun a => ?_⟩, ⟨isb_spec h3, fun a => ?_⟩, ⟨isb_spec h4, fun a => ?_⟩, ⟨isb_spec h5, fun a => ?_⟩,
    ⟨isb_spec h6, fun a => ?_⟩, fun a => ?_, fun a => ?_, fun a => ?_⟩
  · exact h7.resolve_left fun b => x _ a b.1
  · exact h7.resolve_left fun b => x _ a b.2
  · exact h8.resolve_left fun b => x _ a b.1
  · exact h8.resolve_left fun b => x _ a b.2.1
  · exact h8.resolve_left fun b => x _ a b.2.2
  · exact h9.resolve_left fun b => x _ a b
  · exact h10.resolve_left fun b => x _ a b
  · exact h11.resolve_left fun b => x _ a b
def chainb : List It → Q → Q → Bool
  | [], q, e => decide (q = e)
  | i :: l, q, e => decide (q = (i.x, i.y, i.W.dx, i.W.dy)) && ((Nat.beq i.N 1 || same i) &&
      chainb l (i.x + i.N * i.W.ux, i.y + i.N * i.W.uy, i.W.ex, i.W.ey) e)
theorem chainb_spec : ∀ {l q e}, chainb l q e = true → Chained l q e
  | [], q, e, h => by simpa [chainb, Chained] using h
  | i :: l, q, e, h => by
    simp only [chainb, same, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Nat.beq_eq] at h
    exact ⟨h.1, h.2.1, chainb_spec h.2.2⟩
def flagb (sel : It → Cl) : List It → Bool → Bool → Bool
  | [], f, f' => f == f'
  | i :: l, f, f' => (f == (sel i).fi) && flagb sel l (sel i).fo f'
theorem flagb_spec {sel} : ∀ {l f f'}, flagb sel l f f' = true → Flags sel l f f'
  | [], f, f', h => by simpa [flagb, Flags] using h
  | i :: l, f, f', h => by
    simp only [flagb, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1, flagb_spec h.2⟩
def flagsb (l : List It) : Bool := flagb It.a1 l true true && (flagb It.a2 l true true && (flagb It.b1 l true true &&
  (flagb It.b2 l false false && flagb It.b3 l false false)))
theorem flagsb_spec {l} (h : flagsb l = true) : FlagsOK l := by
  simp only [flagsb, Bool.and_eq_true] at h
  exact ⟨flagb_spec h.1, flagb_spec h.2.1, flagb_spec h.2.2.1, flagb_spec h.2.2.2.1, flagb_spec h.2.2.2.2⟩

theorem Chained.append : ∀ {l l' : List It} {q r e : Q}, Chained l q r → Chained l' r e → Chained (l ++ l') q e
  | [], _, _, _, _, h, h' => by cases h; exact h'
  | i :: l, _, _, _, _, h, h' => ⟨h.1, h.2.1, Chained.append h.2.2 h'⟩
theorem Flags.append {sel} : ∀ {l l' : List It} {a b c : Bool}, Flags sel l a b → Flags sel l' b c → Flags sel (l ++ l') a c
  | [], _, _, _, _, h, h' => by cases h; exact h'
  | i :: l, _, _, _, _, h, h' => ⟨h.1, Flags.append h.2 h'⟩
theorem FlagsOK.append {l l'} (h : FlagsOK l) (h' : FlagsOK l') : FlagsOK (l ++ l') :=
  ⟨h.a1.append h'.a1, h.a2.append h'.a2, h.b1.append h'.b1, h.b2.append h'.b2, h.b3.append h'.b3⟩

/-! ## The window `-184 ≤ x < 104`, `-144 ≤ y < 336`

A board is the bits of one natural number; bit `64 + p` is square `p`. The low 64 bits have no meaning (see `LShapedSpiralBase`). -/
def InW (a b : Int) : Prop := -184 ≤ a ∧ a < 104 ∧ -144 ≤ b ∧ b < 336
instance (a b) : Decidable (InW a b) := by unfold InW; infer_instance
def idx (a b : Int) : Nat := ((b + 144) * 288 + (a + 184)).toNat
def bd (N : Nat) (a b : Int) : Bool := decide (InW a b) && N.testBit (idx a b + 64)
structure Rel (N p d : Nat) (s : State) : Prop where
  b : ∀ a c, s.black a c = bd N a c
  x : s.x = (p % 288 : Nat) - 184
  y : s.y = (p / 288 : Nat) - 144
  hd : d < 4
  dx : s.dx = hdx d
  dy : s.dy = hdy d
def nq (p d : Nat) : Nat := p + (Nat.shiftRight 308164200000 (10 * d)) % 1024 - 288
def inside (p : Nat) : Bool :=
  Nat.ble 288 p && (Nat.ble (p + 289) 138240 && (Nat.ble 1 (p % 288) && Nat.ble (p % 288) 286))
theorem inside_iff {p} : inside p = true → 288 ≤ p ∧ p + 289 ≤ 138240 ∧ 1 ≤ p % 288 ∧ p % 288 ≤ 286 := by
  simp only [inside, Bool.and_eq_true, Nat.ble_eq]; exact id
theorem idx_self {p : Nat} : idx ((p % 288 : Nat) - 184) ((p / 288 : Nat) - 144) = p := by unfold idx; omega
theorem Rel.inW {N p d s} (h : Rel N p d s) (hp : inside p = true) : InW s.x s.y := by
  have := inside_iff hp
  rw [h.x, h.y]; unfold InW; omega
theorem Rel.read {N p d s} (h : Rel N p d s) (hp : inside p = true) : s.black s.x s.y = bit N (p + 64) := by
  have := h.inW hp
  rw [h.b, bd, decide_eq_true this, Bool.true_and, h.x, h.y, idx_self, bit_eq]
theorem Rel.step {N p d s} (h : Rel N p d s) (hp : inside p = true) :
    Rel (LSpiral.flipN N p) (nq p (nd (bit N (p + 64)) d)) (nd (bit N (p + 64)) d) (step s) := by
  have hr := h.read hp
  have hi := inside_iff hp
  have hd := h.hd
  have hd4 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  have e0 : Nat.shiftRight 308164200000 (10 * 0) % 1024 = 576 := by decide
  have e1 : Nat.shiftRight 308164200000 (10 * 1) % 1024 = 289 := by decide
  have e2 : Nat.shiftRight 308164200000 (10 * 2) % 1024 = 0 := by decide
  have e3 : Nat.shiftRight 308164200000 (10 * 3) % 1024 = 287 := by decide
  refine ⟨fun a c => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hb := h.b a c
    show (if a = s.x ∧ c = s.y then !(s.black s.x s.y) else s.black a c) = _
    rw [bd] at hb ⊢
    rw [LSpiral.flipN_bit]
    by_cases hz : a = s.x ∧ c = s.y
    · rw [ite_eq_left hz, hr, bit_eq]
      have hw := h.inW hp
      obtain ⟨rfl, rfl⟩ := hz
      have he : idx s.x s.y = p := by rw [h.x, h.y]; exact idx_self
      simp [hw, he]
    · rw [ite_eq_right hz, hb]
      by_cases hw : InW a c
      · have : ¬ p = idx a c := by
          intro he; apply hz; rw [h.x, h.y]; unfold idx at he; unfold InW at hw; omega
        simp [this]
      · simp [hw]
  all_goals
    try simp only [Langton.step, hr]
    try simp only [h.x, h.y, h.dx, h.dy]
    rcases hd4 with rfl | rfl | rfl | rfl <;> cases bit N (p + 64) <;>
      simp [nd, nq, hdx, hdy, e0, e1, e2, e3] <;> omega

/-- follow the word `w` and never enter a square of the mask `M` -/
noncomputable def simM (M : Nat) (w : List Bool) : Nat → Nat → Nat → (Nat → Nat → Nat → Bool) → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → (Nat → Nat → Nat → Bool) → Bool)
    (fun N p d k => k N p d)
    (fun b _ ih N p d k =>
      cond (inside p && (sameB (bit N (p + 64)) b && !(bit M (p + 64))))
        (force (nd b d) fun d' => force (nq p d') fun p' => force (LSpiral.flipN N p) fun N' => ih N' p' d' k)
        false) w
theorem simM_cons (M b w N p d k) : simM M (b :: w) N p d k =
    cond (inside p && (sameB (bit N (p + 64)) b && !(bit M (p + 64))))
      (force (nd b d) fun d' => force (nq p d') fun p' => force (LSpiral.flipN N p) fun N' => simM M w N' p' d' k)
      false := rfl
def isEnd (N' p' d' N p d : Nat) : Bool := Nat.beq N N' && (Nat.beq p p' && Nat.beq d d')
/-- a verified run: from board `N`, square `p`, heading `d` the ant makes the turns `w`, avoids `M`, and ends at `N' p' d'` -/
def Leg (M : Nat) (w : List Bool) (N p d N' p' d' : Nat) : Prop := ∀ s, Rel N p d s →
  foll w s ∧ Rel N' p' d' (run w.length s) ∧ ∀ a c, vl (evS w s) a c ≠ [] → InW a c ∧ bd M a c = false
theorem Leg.of_sim {M w} : ∀ {N p d N' p' d'}, simM M w N p d (isEnd N' p' d') = true → Leg M w N p d N' p' d' := by
  induction w with
  | nil =>
    intro N p d N' p' d' hk s h
    have h1 : isEnd N' p' d' N p d = true := hk
    simp only [isEnd, Bool.and_eq_true] at h1
    obtain rfl := Nat.eq_of_beq_eq_true h1.1
    obtain rfl := Nat.eq_of_beq_eq_true h1.2.1
    obtain rfl := Nat.eq_of_beq_eq_true h1.2.2
    exact ⟨trivial, h, fun _ _ h => (h rfl).elim⟩
  | cons b w ih =>
    intro N p d N' p' d' hk s h
    rw [simM_cons] at hk
    simp only [force_eq] at hk
    cases hc : (inside p && (sameB (bit N (p + 64)) b && !(bit M (p + 64))))
    · rw [hc] at hk; cases hk
    · rw [hc] at hk
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨hp, hb, hm⟩ := hc
      obtain rfl := sameB_eq hb
      have hr := h.read hp
      obtain ⟨f, r, v⟩ := ih hk _ (h.step hp)
      refine ⟨⟨hr, f⟩, r, fun a c ha => ?_⟩
      rw [evS_cons _ w s hr, vl_cons] at ha
      by_cases hz : s.x = a ∧ s.y = c
      · have hw := h.inW hp
        obtain ⟨rfl, rfl⟩ := hz
        refine ⟨hw, ?_⟩
        rw [bd, h.x, h.y, idx_self, ← bit_eq, hm, Bool.and_false]
      · rw [ite_eq_right hz] at ha; exact v a c ha
theorem Leg.trans {M w₁ w₂ N p d N' p' d' N₂ p₂ d₂} (h1 : Leg M w₁ N p d N' p' d') (h2 : Leg M w₂ N' p' d' N₂ p₂ d₂) :
    Leg M (w₁ ++ w₂) N p d N₂ p₂ d₂ := by
  intro s h
  obtain ⟨f1, r1, v1⟩ := h1 s h
  obtain ⟨f2, r2, v2⟩ := h2 _ r1
  refine ⟨foll_append _ _ _ f1 f2, by rw [List.length_append, run_add]; exact r2, fun a c h => ?_⟩
  rw [evS_append _ _ _ f1, vl_append] at h
  by_cases h' : vl (evS w₁ s) a c = []
  · rw [h', List.nil_append] at h; exact v2 a c h
  · exact v1 a c h'
end JointChain

namespace JointChain
open Langton
/-! ## Verified blocks of laps -/
theorem words_append (l l' : List It) : words (l ++ l') = words l ++ words l' := List.flatMap_append ..
/-- the pieces `l` lead from `q` to `e`, can be lengthened at the lines of `F`, and are a verified run on the base boards -/
structure Good (F : Fam) (M : Nat) (l : List It) (q e : Q) (N p d N' p' d' : Nat) : Prop where
  ok : ∀ i ∈ l, ItOK F i
  ch : Chained l q e
  fl : FlagsOK l
  leg : Leg M (words l) N p d N' p' d'
theorem Good.append {F M l l' q r e N p d N' p' d' N₂ p₂ d₂} (h : Good F M l q r N p d N' p' d')
    (h' : Good F M l' r e N' p' d' N₂ p₂ d₂) : Good F M (l ++ l') q e N p d N₂ p₂ d₂ :=
  ⟨fun i hi => (List.mem_append.1 hi).elim (h.ok i) (h'.ok i), h.ch.append h'.ch, h.fl.append h'.fl,
    by rw [words_append]; exact h.leg.trans h'.leg⟩
theorem Good.of {F M l q e N p d N' p' d'} (h1 : l.all (itb F) = true) (h2 : (chainb l q e && flagsb l) = true)
    (h3 : simM M (words l) N p d (isEnd N' p' d') = true) : Good F M l q e N p d N' p' d' := by
  rw [Bool.and_eq_true] at h2
  exact ⟨fun i hi => itb_spec (List.all_eq_true.1 h1 i hi), chainb_spec h2.1, flagsb_spec h2.2, Leg.of_sim h3⟩

/-- the four extra squares of the next pair of joints, and those of all `n - 1` later pairs -/
def P1 (a b : Int) : Bool :=
  decide (a = 67 ∧ b = 76) || (decide (a = 67 ∧ b = 80) || (decide (a = 99 ∧ b = 112) || decide (a = 102 ∧ b = 115)))
def ex (n : Nat) (a b : Int) : Bool := (List.range (n - 1)).any fun i : Nat => P1 (a - 64 * i) (b - 64 * i)
theorem ex_succ (n : Nat) (a b : Int) : ex (n + 2) a b = (P1 a b || ex (n + 1) (a - 64) (b - 64)) := by
  unfold ex
  rw [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega, List.range_succ_eq_map, List.any_cons, List.any_map]
  congr 1
  · simp
  · congr 1; funext i; simp only [Function.comp]
    congr 1 <;> omega
theorem P1_spec {a b} (h : P1 a b = true) : 67 ≤ a ∧ a ≤ 102 ∧ 76 ≤ b ∧ b ≤ 115 := by
  simp only [P1, Bool.or_eq_true, decide_eq_true_eq] at h; omega

/-- `t` is the board of the family with `n` pairs of joints left and `K` inserted periods, moved by `(ox, oy)`,
except at squares marked in `D`, to which the ant never returns -/
structure Rep (F : Fam) (D N n : Nat) (K : Par) (ox oy : Int) (t : State) : Prop where
  ps : pos t = (24 + sX K + ox, sY K + oy, 0, 1)
  col : ∀ a b, bd D (GX F K a) (GY F K b) = false →
    t.black (a + ox) (b + oy) = (bd N (GX F K a) (GY F K b) || ex n (a - sX K) (b - sY K))

/-- the family in terms of numbers: `x1 = -77`, `x2 = -30`, `y1 = -28`, and `y2` above the extra squares -/
structure Std (F : Fam) : Prop where
  ok : F.Ok
  x1 : F.x1 = -77
  x2 : F.x2 = -30
  y1 : F.y1 = -28
theorem GX_hi {F : Fam} (h : Std F) (K : Par) {a : Int} (ha : 67 ≤ a - sX K) : GX F K a = a - sX K := by
  simp only [GX, sX, h.x1, h.x2] at *
  unfold g; (repeat' split) <;> omega
theorem GY_mid {F : Fam} (h : Std F) (hy : 115 < F.y2) (K : Par) {b : Int} (h1 : 76 ≤ b - sY K) (h2 : b - sY K ≤ 115) :
    GY F K b = b - sY K := by
  have h3 := h.ok.2.2.1
  simp only [GY, sY, h.y1] at *
  have e : g (-28) 4 K.b1 b = b - K.b1 * 4 := by unfold g; (repeat' split) <;> omega
  have e2 : g F.y2 F.p2 K.b2 (b - K.b1 * 4) = b - K.b1 * 4 := by unfold g; rw [ite_eq_left (by omega)]
  rw [e, e2]; unfold g; rw [ite_eq_left (by omega)]

theorem ex_unvisited {F : Fam} (h : Std F) {n M : Nat} (hn : 2 ≤ n → 115 < F.y2 ∧
      (bd M 67 76 && (bd M 67 80 && (bd M 99 112 && bd M 102 115))) = true) (K : Par) {a b : Int}
    (hw : InW (GX F K a) (GY F K b)) (hm : bd M (GX F K a) (GY F K b) = false) : ex n (a - sX K) (b - sY K) = false := by
  rw [Bool.eq_false_iff]
  intro he
  simp only [ex, List.any_eq_true, List.mem_range] at he
  obtain ⟨i, hi, hp⟩ := he
  obtain ⟨hy, hq⟩ := hn (by omega)
  have hs := P1_spec hp
  have hx := GX_hi h K (a := a) (by omega)
  cases i with
  | zero =>
    have hy' := GY_mid h hy K (b := b) (by omega) (by omega)
    rw [hx, hy'] at hm
    simp only [P1, Bool.or_eq_true, decide_eq_true_eq] at hp
    simp only [Bool.and_eq_true] at hq
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [show a - sX K = 67 by omega, show b - sY K = 76 by omega, hq.1] at hm; cases hm
    · rw [show a - sX K = 67 by omega, show b - sY K = 80 by omega, hq.2.1] at hm; cases hm
    · rw [show a - sX K = 99 by omega, show b - sY K = 112 by omega, hq.2.2.1] at hm; cases hm
    · rw [show a - sX K = 102 by omega, show b - sY K = 115 by omega, hq.2.2.2] at hm; cases hm
  | succ i => unfold InW at hw; omega

/-- one block of laps on every board of the family -/
theorem Rep.block {F : Fam} (hF : Std F) {D M N n N' p' d' : Nat} {l : List It} {e : Q}
    (G : Good F M l (24, 0, 0, 1) e N 41680 0 N' p' d') (hD : ∀ a b, bd M a b = false → bd D a b = false)
    (hn : 2 ≤ n → 115 < F.y2 ∧ (bd M 67 76 && (bd M 67 80 && (bd M 99 112 && bd M 102 115))) = true)
    {K : Par} {ox oy : Int} {t : State} (h : Rep F D N n K ox oy t) :
    let W := words (l.map (full F K))
    foll W t ∧ pos (run W.length t) = (e.1 + sX K + ox, e.2.1 + sY K + oy, e.2.2) ∧
    ∀ a b, bd D (GX F K a) (GY F K b) = false →
      (run W.length t).black (a + ox) (b + oy) = (bd N' (GX F K a) (GY F K b) || ex n (a - sX K) (b - sY K)) := by
  intro W
  let s : State := { black := bd N, x := 24, y := 0, dx := 0, dy := 1 }
  have hs : Rel N 41680 0 s := ⟨fun _ _ => rfl, rfl, rfl, by decide, rfl, rfl⟩
  obtain ⟨hf, hr, hv⟩ := G.leg s hs
  have es : evS (words l) s = evs l := (chained_ev l _ e (fun i hi => (G.ok i hi).W) G.ch).1
  rw [es] at hv
  have key : ∀ a b, vl (evs l) (GX F K a) (GY F K b) ≠ [] → bd D (GX F K a) (GY F K b) = false ∧ ex n (a - sX K) (b - sY K) = false := by
    intro a b hz
    have := hv _ _ hz
    exact ⟨hD _ _ this.2, ex_unvisited hF hn K this.1 this.2⟩
  have st := stretch hF.ok K G.ok G.ch G.fl hf rfl ox oy (by rw [h.ps]; simp) (t := t) (by
    intro a b hz
    rw [h.col a b (key a b hz).1, (key a b hz).2, Bool.or_false])
  refine ⟨st.1, st.2.1, fun a b hd => ?_⟩
  by_cases hz : vl (evs l) (GX F K a) (GY F K b) = []
  · have h1 := (st.2.2 a b).2 hz
    have h2 := ((good_of_foll _ _ hf).1 (GX F K a) (GY F K b)).2
    rw [es, hz] at h2
    rw [h1, h.col a b hd, ← hr.b, h2]; rfl
  · have h1 := (st.2.2 a b).1 (by rw [h.col a b hd, (key a b hz).2, Bool.or_false])
    rw [h1, (key a b hz).2, Bool.or_false, hr.b]

/-! ## From one block to the next -/
/-- finite comparison of the board after a block with the first board of the next block -/
def cell (D N D' N' : Nat) (hp : Bool) (lx ly rx ry a b : Int) : Bool :=
  bd D' rx ry || (!bd D lx ly && ((bd N lx ly || (hp && P1 a b)) == bd N' rx ry))

/-- the finite check, one strip of 26 columns at a time -/
def strip (D N D' N' : Nat) (hp : Bool) (ly rx ry : Int → Int) (i : Nat) : Bool :=
  (List.range 672).all fun v => (List.range 26).all fun u =>
    cell D N D' N' hp ((26 * i + u : Nat) - 248) (ly ((v : Int) - 208)) (rx ((26 * i + u : Nat) - 248)) (ry ((v : Int) - 208))
      ((26 * i + u : Nat) - 248) ((v : Int) - 208)
theorem bd_out {N : Nat} {a b : Int} (h : ¬ InW a b) : bd N a b = false := by simp [bd, h]
theorem strip_spec {D N D' N' hp} {ly rx ry : Int → Int} (h : ∀ i, i < 16 → strip D N D' N' hp ly rx ry i = true)
    (o1 : ∀ a, ¬ (-248 ≤ a ∧ a < 168) → ¬ (-184 ≤ rx a ∧ rx a < 104))
    (o2 : ∀ b, ¬ (-208 ≤ b ∧ b < 464) → ¬ (-144 ≤ ly b ∧ ly b < 336) ∧ ¬ (-144 ≤ ry b ∧ ry b < 336)) (a b : Int) :
    cell D N D' N' hp a (ly b) (rx a) (ry b) a b = true := by
  by_cases hw : (-248 ≤ a ∧ a < 168) ∧ (-208 ≤ b ∧ b < 464)
  · have h0 := h ((a + 248).toNat / 26) (by omega)
    have h1 := List.all_eq_true.1 h0 (b + 208).toNat (List.mem_range.2 (by omega))
    have h2 := List.all_eq_true.1 h1 ((a + 248).toNat % 26) (List.mem_range.2 (by omega))
    rwa [show ((26 * ((a + 248).toNat / 26) + (a + 248).toNat % 26 : Nat) : Int) - 248 = a by omega,
      show (((b + 208).toNat : Nat) : Int) - 208 = b by omega] at h2
  · have hP : P1 a b = false := by
      rw [Bool.eq_false_iff]; intro h; have := P1_spec h; omega
    have e : ¬ InW a (ly b) ∧ ¬ InW (rx a) (ry b) := by
      unfold InW
      by_cases ha : -248 ≤ a ∧ a < 168
      · have := o2 b (fun hb => hw ⟨ha, hb⟩); omega
      · have := o1 a ha; omega
    simp [cell, bd_out e.1, bd_out e.2, hP]
end JointChain
