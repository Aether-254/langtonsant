import AntSurgery.Sheets
import AntSurgery.Grid

set_option autoImplicit false

namespace Cert1

open AntSurgery AntSurgery.Walk AntSurgery.Trail AntSurgery.Grid

/-! ## Root node and standard clean span -/

def rootRecord : Grid.Record := ⟨28, 23, 21, ⟨10137, 56, 3⟩⟩
def rootFinish : Finish := rootRecord.finish
def rootHalt : Halt := ⟨rootFinish, 0⟩
def rootNode : Node := ⟨[], [], [], []⟩

def cleanSpan : Span where
  s := -1
  t := -1
  low := 26
  high := 31
  unit := 1
  loss := 0
  line := fun _ => 26

def walkNode (q : Square) : Node := ⟨[q], [], [], []⟩
def cleanNode (q : Square) : Node := ⟨[q], [], [cleanSpan], []⟩

theorem root_shows : Shows 28 23 28 23 0 0 (start []) := by
  refine ⟨by simp [start], by simp [start], rfl, ?_⟩
  intro i j _
  simp [start]

theorem root_test_ok : rootRecord.test 0 = true := by decide +kernel

theorem root_valid : rootFinish.Valid [] :=
  Record.ok root_shows (by simp) root_test_ok

theorem root_settled : rootNode.Settled (.walk rootHalt) :=
  ⟨rfl, rfl, root_valid⟩

theorem root_margins : rootNode.Margins (.walk rootHalt) := trivial

/-! ## Generic patch lemmas for K = 1 (zero `decide` overhead) -/

theorem handled_of_walk_node {T : List (Node × How)} {idx : Nat} {z : Square} {how : How}
    (hat : T[idx]? = some (walkNode z, how)) :
    Handled T rootNode z := by
  intro qs hqs
  have hq : qs = [] := by simpa [rootNode, Node.zones, slicings] using hqs
  subst hq
  let F := rootNode.family (rootNode.squares ++ [z]) [] []
  let p : Patch 1 := ⟨idx, [z], [], [], ⟨fun _ => 0, fun _ => 0, []⟩⟩
  refine ⟨[p], fun _ => 1, fun _ => 1, ?_⟩
  refine ⟨?_, fun _ => by omega, ?_, ?_, ?_, ?_⟩
  · intro q hq
    have : q = p := List.mem_singleton.mp hq
    subst this
    refine ⟨(walkNode z, how), hat, ?_⟩
    refine ⟨.refl _, ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr; cases hr
    · intro r hr; cases hr
    · intro l hl; cases hl
    · rfl
    · intro _; rfl
  · intro A hA a
    rcases List.mem_cons.mp hA with rfl | hA
    · exact Or.inr (by simp [Node.family, rootNode, Node.zones, fan])
    · have : A = p.points := List.mem_singleton.mp hA
      subst this
      exact Or.inr rfl
  · intro A hA a
    rcases List.mem_cons.mp hA with rfl | hA
    · have hf0 : F.points.first a = 0 := by simp [F, Node.family, rootNode, Node.zones, fan]
      rw [hf0]; exact ⟨by omega, fun _ => by omega⟩
    · have : A = p.points := List.mem_singleton.mp hA
      subst this
      change 0 ≤ 1 ∧ (0 = 0 → 0 < 1)
      exact ⟨by omega, fun _ => by omega⟩
  · intro A hA l hl
    rcases List.mem_cons.mp hA with rfl | hA
    · cases hl
    · have : A = p.points := List.mem_singleton.mp hA
      subst this
      cases hl
  · intro x _ hx
    refine ⟨p.points, List.mem_cons_self, ?_, fun l hl => by cases hl⟩
    intro a
    obtain ⟨t, ht⟩ := hx.1 a
    refine ⟨t, ?_⟩
    simpa [F, Node.family, rootNode, Node.zones, fan, p] using ht

theorem ray_away (z : Square) : rootNode.Away z (-2, -2) :=
  ⟨⟨Or.inr rfl, Or.inr rfl⟩, fun _ hy => by simp [rootNode] at hy, fun _ hg => by simp [rootNode, Node.zones] at hg⟩

theorem ray_known_of_clean_node {T : List (Node × How)} {idx : Nat} {z : Square} {how : How}
    (hat : T[idx]? = some (cleanNode z, how))
    (hhi : 31 ≤ along (-1) (-1) z) :
    ∀ qs ∈ slicings z rootNode.zones,
      (rootNode.family (rootNode.squares ++ [z]) qs [rayGap z (-2, -2)]).Known T := by
  intro qs hqs
  have hq : qs = [] := by simpa [rootNode, Node.zones, slicings] using hqs
  subst hq
  let F := rootNode.family (rootNode.squares ++ [z]) [] [rayGap z (-2, -2)]
  let p : Patch 1 := ⟨idx, [z], [], [⟨0, [⟨0, by omega⟩]⟩], ⟨fun _ => 0, fun _ => 1, []⟩⟩
  refine ⟨[p], fun _ => 0, fun _ => 1, ?_⟩
  refine ⟨?_, fun _ => by omega, ?_, ?_, ?_, ?_⟩
  · intro q hq
    have : q = p := List.mem_singleton.mp hq
    subst this
    refine ⟨(cleanNode z, how), hat, ?_⟩
    refine ⟨.refl _, ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr
      have : r = (cleanSpan, ⟨0, [⟨0, by omega⟩]⟩) := List.mem_singleton.mp hr
      subst this
      exact ⟨⟨0, by simp [Change.at_, cleanSpan, p]⟩, fun a _ => by simp [cleanSpan, p]⟩
    · intro r hr
      have : r = (cleanSpan, ⟨0, [⟨0, by omega⟩]⟩) := List.mem_singleton.mp hr
      subst this
      exact Or.inl (by simp [Change.at_, cleanSpan, p])
    · intro l hl; cases hl
    · change [stretch [(rayGap z (-2, -2), 0 + (0 : Int))] z] = [stretch [(cleanSpan, 0 + (0 : Int))] z]
      simp [stretch, periods, plus]
    · intro a
      have ha0 : a.val = 0 := by have := a.isLt; change a.val < 1 at this; omega
      have ha : a = ⟨0, by simp [rootNode, Node.zones]⟩ := Fin.ext ha0
      subst ha
      have hdiv : (-2 : Int) / 2 = -1 := rfl
      change [stretch [(rayGap z (-2, -2), 0 + (1 : Int))] z] = [stretch [(cleanSpan, 0 + (1 : Int))] z]
      simp only [stretch, rayGap, cleanSpan, hdiv, hhi, Int.le_refl, ite_true]
  · intro A hA a
    have ha0 : a.val = 0 := by have := a.isLt; change a.val < 1 at this; omega
    rcases List.mem_cons.mp hA with rfl | hA
    · exact Or.inl (by simp [Node.family, rootNode, Node.zones, fan, ha0])
    · have : A = p.points := List.mem_singleton.mp hA
      subst this
      exact Or.inl (by simp [p])
  · intro A hA a
    have ha0 : a.val = 0 := by have := a.isLt; change a.val < 1 at this; omega
    rcases List.mem_cons.mp hA with rfl | hA
    · exact ⟨by simp [Node.family, rootNode, Node.zones, fan, ha0],
             fun h => by simp [Node.family, rootNode, Node.zones, fan, ha0] at h⟩
    · have : A = p.points := List.mem_singleton.mp hA
      subst this
      exact ⟨by simp [p], fun h => by simp [p] at h⟩
  · intro A hA l hl
    rcases List.mem_cons.mp hA with rfl | hA
    · cases hl
    · have : A = p.points := List.mem_singleton.mp hA
      subst this
      cases hl
  · intro x _ hx
    refine ⟨p.points, List.mem_cons_self, ?_, fun l hl => by cases hl⟩
    intro a
    have ha0 : a.val = 0 := by have := a.isLt; change a.val < 1 at this; omega
    obtain ⟨t, ht⟩ := hx.1 a
    refine ⟨t, ?_⟩
    simpa [Node.family, rootNode, Node.zones, fan, ha0, p] using ht

/-! ## O(N) sliding-window kernel checker for `CleanFacts` on zone `[26, 30]` -/

def packXY (x y : Nat) : Nat := x + 256 * y
def unX (c : Nat) : Nat := c % 256
def unY (c : Nat) : Nat := (c >>> 8) % 256

def winMod : Nat := Nat.shiftLeft 1 1680
def pushWin (win x y : Nat) : Nat := packXY x y + 65536 * (win % winMod)
def getWin (win k : Nat) : Nat := (win >>> (16 * k)) % 65536

theorem winMod_eq : winMod = 2 ^ 1680 := Nat.one_shiftLeft 1680

theorem packXY_lt {x y : Nat} (hx : x ≤ 190) (hy : y ≤ 190) : packXY x y < 65536 := by
  unfold packXY; omega

theorem unX_pack {x y : Nat} (hx : x ≤ 190) : unX (packXY x y) = x := by
  unfold unX packXY; omega

theorem unY_pack {x y : Nat} (hx : x ≤ 190) (hy : y ≤ 190) : unY (packXY x y) = y := by
  unfold unY packXY
  rw [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 8 = 256 by rfl]
  omega

theorem getWin_zero (win x y : Nat) (hx : x ≤ 190) (hy : y ≤ 190) :
    getWin (pushWin win x y) 0 = packXY x y := by
  unfold getWin pushWin
  have hlt := packXY_lt hx hy
  rw [Nat.mul_zero, Nat.shiftRight_zero]
  omega

theorem getWin_succ (win x y k : Nat) (hx : x ≤ 190) (hy : y ≤ 190) (hk : k < 105) :
    getWin (pushWin win x y) (k + 1) = getWin win k := by
  unfold getWin pushWin
  have hlt := packXY_lt hx hy
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  rw [show 16 * (k + 1) = 16 + 16 * k by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul,
      show (2 : Nat) ^ 16 = 65536 by rfl]
  have hdiv : (packXY x y + 65536 * (win % winMod)) / 65536 = win % winMod := by omega
  rw [hdiv]
  have hpow : winMod = 2 ^ (16 * k) * (65536 * 2 ^ (16 * (104 - k))) := by
    have h1 : (2 : Nat) ^ 1680 = 2 ^ (16 * k + (16 + 16 * (104 - k))) :=
      congrArg (2 ^ ·) (by omega)
    rw [winMod_eq, h1, Nat.pow_add, Nat.pow_add, show (2 : Nat) ^ 16 = 65536 by rfl]
  calc win % winMod / 2 ^ (16 * k) % 65536
      = (win % winMod / 2 ^ (16 * k) + 65536 * (2 ^ (16 * (104 - k)) * (win / winMod))) % 65536 :=
          (Nat.add_mul_mod_self_left _ _ _).symm
    _ = (win % winMod + 2 ^ (16 * k) * (65536 * (2 ^ (16 * (104 - k)) * (win / winMod)))) / 2 ^ (16 * k) % 65536 := by
          rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega : 0 < 2))]
    _ = (win % winMod + winMod * (win / winMod)) / 2 ^ (16 * k) % 65536 := by
          rw [hpow, Nat.mul_assoc, Nat.mul_assoc]
    _ = win / 2 ^ (16 * k) % 65536 := by
          rw [Nat.mod_add_div]

def inZone26 (ox oy x y : Nat) : Bool :=
  Nat.ble (x + y + 26) (ox + oy) && Nat.ble (ox + oy) (x + y + 30)

theorem inZone26_iff (ox oy x y : Nat) :
    inZone26 ox oy x y = true ↔
      26 ≤ along (-1) (-1) ((x : Int) - ox, (y : Int) - oy) ∧
      along (-1) (-1) ((x : Int) - ox, (y : Int) - oy) ≤ 30 := by
  unfold inZone26 along
  simp only [Bool.and_eq_true, Nat.ble_eq]
  omega

def fitsBox (x y : Nat) : Bool :=
  cond (Nat.ble 1 x) (cond (Nat.ble 1 y) (cond (Nat.ble x 190) (Nat.ble y 190) false) false) false

theorem fitsBox_true {x y : Nat} (h : fitsBox x y = true) : (1 ≤ x ∧ x ≤ 190) ∧ (1 ≤ y ∧ y ≤ 190) := by
  unfold fitsBox at h
  simp only [Bool.cond_false_right, Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨⟨h.1, h.2.2.1⟩, ⟨h.2.1, h.2.2.2⟩⟩

/-- Run `rem` steps tracking the 106-entry sliding window `win`, consecutive match streaks `sp`/`sn`,
    and checking `ZoneFacts.visits` on `lo = 26, hi = 30` for every step `n < last`.
    At step `t`, `win` holds `(pos(t-1), ..., pos(t-106))`.
    Then `pos(t)` is compared with `getWin win 103` = `pos(t-104)`.
    And if `t ≥ 105` and `t - 105 < last`, we check `getWin win 104` = `pos(t-105)`:
    if it is in `[26, 30]`, we require `t ≥ 209` (i.e. `t - 105 ≥ 104`) and `(sp' ≥ 106 ∨ sn' ≥ 106)`. -/
def zoneLoop (ox oy last : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _, _, _, _ => true
  | rem + 1, t, x, y, d, g, win, sp, sn =>
    cond (fitsBox x y)
      (let p104 := getWin win 103
       let px := unX p104
       let py := unY p104
       let sp' := cond (Nat.ble 104 t)
                    (cond (Nat.beq (Nat.add x 2) px && Nat.beq (Nat.add y 2) py) (Nat.add sp 1) 0) 0
       let sn' := cond (Nat.ble 104 t)
                    (cond (Nat.beq x (Nat.add px 2) && Nat.beq y (Nat.add py 2)) (Nat.add sn 1) 0) 0
       let okVisit :=
         cond (Nat.ble 105 t && Nat.blt (Nat.sub t 105) last)
           (let p105 := getWin win 104
            cond (inZone26 ox oy (unX p105) (unY p105))
              (Nat.ble 209 t && (Nat.ble 106 sp' || Nat.ble 106 sn'))
              true)
           true
       cond okVisit
         (let win' := pushWin win x y
          let k := digit x y
          let d' := cond (dark g k) (Nat.mod (Nat.add d 3) 4) (Nat.mod (Nat.add d 1) 4)
          zoneLoop ox oy last rem (Nat.add t 1) (goX d' x) (goY d' y) d' (flipped g k) win' sp' sn')
         false)
      false

/-- Also check Clear(0, -1, -1, 26), Clear(0, -1, -1, 31), and off at step `last`. -/
def clearCheck (ox oy : Nat) (h : Fin 4) (x y : Nat) : Bool :=
  if h = 1 then Nat.blt (ox + oy) (x + y + 26) else Nat.ble (x + y + 31) (ox + oy)

def clearLoop (ox oy : Nat) (h : Fin 4) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => true
  | rem + 1, x, y, d, g =>
    cond (fitsBox x y)
      (cond (clearCheck ox oy h x y)
         (let k := digit x y
          let d' := cond (dark g k) (Nat.mod (Nat.add d 3) 4) (Nat.mod (Nat.add d 1) 4)
          clearLoop ox oy h rem (goX d' x) (goY d' y) d' (flipped g k))
         false)
      false

def zoneAndClear (R : Grid.Record) (qx qy : Nat) : Bool :=
  let g0 := flipped 0 (digit qx qy)
  let okZone := zoneLoop R.x0 R.y0 R.finish.time (R.finish.time + 106) 0 R.x0 R.y0 0 g0 0 0 0
  let okClear := far (fun _ _ => true) R.finish.time
    (fun x y d g => clearLoop R.x0 R.y0 R.finish.heading 104 x y d g)
    R.x0 R.y0 0 g0
  okZone && okClear

theorem clearLoop_sound {ox oy : Nat} {h : Fin 4} {n x y d g : Nat} {a : World}
    (s : Shows ox oy x y d g a) (ok : clearLoop ox oy h n x y d g = true) :
    ∀ i, i < n →
      if h = 1 then along (-1) (-1) (run i a).pos < 26
      else 31 ≤ along (-1) (-1) (run i a).pos := by
  induction n generalizing x y d g a with
  | zero => intro i hi; omega
  | succ n ih =>
    unfold clearLoop at ok
    cases hf : fitsBox x y with
    | false => rw [hf] at ok; exact absurd ok Bool.false_ne_true
    | true =>
      rw [hf] at ok
      obtain ⟨hx, hy⟩ := fitsBox_true hf
      simp only [Bool.cond_true] at ok
      cases hc : clearCheck ox oy h x y with
      | false => rw [hc] at ok; exact absurd ok Bool.false_ne_true
      | true =>
        rw [hc] at ok
        simp only [Bool.cond_true] at ok
        have s' : Shows ox oy
            (goX (cond (dark g (digit x y)) (Nat.mod (Nat.add d 3) 4) (Nat.mod (Nat.add d 1) 4)) x)
            (goY (cond (dark g (digit x y)) (Nat.mod (Nat.add d 3) 4) (Nat.mod (Nat.add d 1) 4)) y)
            (cond (dark g (digit x y)) (Nat.mod (Nat.add d 3) 4) (Nat.mod (Nat.add d 1) 4))
            (flipped g (digit x y)) (step a) := by
          cases hd : dark g (digit x y)
          · simpa [hd] using s.step hx hy.1 (t := 1) (by rw [hd]; rfl)
          · simpa [hd] using s.step hx hy.1 (t := 3) (by rw [hd]; rfl)
        intro i hi
        cases i with
        | zero =>
          change if h = 1 then along (-1) (-1) a.pos < 26 else 31 ≤ along (-1) (-1) a.pos
          have hp : a.pos = ((x : Int) - ox, (y : Int) - oy) := Prod.ext s.posx s.posy
          rw [hp]
          unfold clearCheck at hc
          by_cases h1 : h = 1
          · simp only [h1, ite_true, Nat.blt_eq] at hc ⊢; unfold along; omega
          · simp only [h1, ite_false, Nat.ble_eq] at hc ⊢; unfold along; omega
        | succ i =>
          exact ih s' ok i (by omega)

/-- Invariant for `zoneLoop`:
    - `WinOk a ox oy t win`: for every `k < 105` with `k + 1 ≤ t`, `getWin win k` stores `(run (t - 1 - k) a).pos` shifted by `(ox, oy)` and in `[1..190]`.
    - `StreakOk a t sp sn`: for every `j < sp` (resp. `j < sn`), `t ≥ 104 + j + 1` and `(run (t - 1 - j) a).pos = plus (run (t - 1 - j - 104) a).pos (-2, -2)` (resp. `(2, 2)`). -/
def WinOk (a : World) (ox oy t win : Nat) : Prop :=
  ∀ k, k < 105 → k + 1 ≤ t →
    let px := unX (getWin win k)
    let py := unY (getWin win k)
    (1 ≤ px ∧ px ≤ 190) ∧ (1 ≤ py ∧ py ≤ 190) ∧
    (run (t - 1 - k) a).pos = ((px : Int) - ox, (py : Int) - oy)

def StreakOk (a : World) (t s : Nat) (sig : Int) : Prop :=
  ∀ j, j < s → 104 ≤ t - 1 - j ∧ j + 1 ≤ t ∧
    (run (t - 1 - j) a).pos = plus (run (t - 1 - j - 104) a).pos (-2 * sig, -2 * sig)

theorem zoneLoop_sound {a : World} {ox oy last rem t x y d g win sp sn : Nat}
    (s : Shows ox oy x y d g (run t a))
    (hw : WinOk a ox oy t win)
    (hsp : StreakOk a t sp 1)
    (hsn : StreakOk a t sn (-1))
    (ok : zoneLoop ox oy last rem t x y d g win sp sn = true) :
    ∀ n, t ≤ n + 105 → n + 105 < t + rem → n < last →
      26 ≤ along (-1) (-1) (run n a).pos → along (-1) (-1) (run n a).pos ≤ 30 →
      104 ≤ n ∧ ∃ σ : Int, (σ = 1 ∨ σ = -1) ∧ ∀ j, j < 106 →
        (run (n + j) a).pos = plus (run (n + j - 104) a).pos (2 * (-1) * σ, 2 * (-1) * σ) := by
  induction rem generalizing t x y d g win sp sn with
  | zero => intro n h1 h2; omega
  | succ rem ih =>
    unfold zoneLoop at ok
    cases hf : fitsBox x y with
    | false => rw [hf] at ok; exact absurd ok Bool.false_ne_true
    | true =>
      rw [hf] at ok
      obtain ⟨hx, hy⟩ := fitsBox_true hf
      simp only [Bool.cond_true] at ok
      let p104 := getWin win 103
      let px := unX p104
      let py := unY p104
      let sp' := cond (Nat.ble 104 t)
                   (cond (Nat.beq (Nat.add x 2) px && Nat.beq (Nat.add y 2) py) (Nat.add sp 1) 0) 0
      let sn' := cond (Nat.ble 104 t)
                   (cond (Nat.beq x (Nat.add px 2) && Nat.beq y (Nat.add py 2)) (Nat.add sn 1) 0) 0
      let okVisit :=
        cond (Nat.ble 105 t && Nat.blt (Nat.sub t 105) last)
          (let p105 := getWin win 104
           cond (inZone26 ox oy (unX p105) (unY p105))
             (Nat.ble 209 t && (Nat.ble 106 sp' || Nat.ble 106 sn'))
             true)
          true
      change cond okVisit _ false = true at ok
      have hokv : okVisit = true := by
        cases h : okVisit
        · rw [h] at ok; exact absurd ok Bool.false_ne_true
        · rfl
      rw [hokv] at ok
      simp only [Bool.cond_true] at ok
      -- Prove StreakOk for sp' and sn' at t + 1
      have hsp' : StreakOk a (t + 1) sp' 1 := by
        intro j hj
        by_cases ht104 : 104 ≤ t
        · have hble : Nat.ble 104 t = true := Nat.ble_eq.mpr ht104
          by_cases hmatch : (Nat.beq (Nat.add x 2) px && Nat.beq (Nat.add y 2) py) = true
          · have hsp_eq : sp' = sp + 1 := by simp [sp', hble, hmatch]
            rw [hsp_eq] at hj
            cases j with
            | zero =>
              have hw103 := hw 103 (by omega) (by omega)
              simp only [Bool.and_eq_true, Nat.beq_eq] at hmatch
              have hmx : x + 2 = px := hmatch.1
              have hmy : y + 2 = py := hmatch.2
              refine ⟨by omega, by omega, ?_⟩
              have hpos_t : (run t a).pos = ((x : Int) - ox, (y : Int) - oy) := Prod.ext s.posx s.posy
              have hpos_prev : (run (t - 104) a).pos = ((px : Int) - ox, (py : Int) - oy) := by
                simpa [p104, px, py, show t - 1 - 103 = t - 104 by omega] using hw103.2.2
              rw [show t + 1 - 1 - 0 = t by omega, hpos_t, hpos_prev]
              unfold plus; refine Prod.ext ?_ ?_ <;> omega
            | succ j =>
              have hprev := hsp j (by omega)
              refine ⟨by omega, by omega, ?_⟩
              rw [show t + 1 - 1 - (j + 1) = t - 1 - j by omega]
              exact hprev.2.2
          · have hsp_eq : sp' = 0 := by
              have hf' : (Nat.beq (Nat.add x 2) px && Nat.beq (Nat.add y 2) py) = false :=
                Bool.eq_false_iff.mpr hmatch
              simp [sp', hble, hf']
            omega
        · have hble : Nat.ble 104 t = false := Bool.eq_false_iff.mpr (fun h => ht104 (Nat.ble_eq.mp h))
          have hsp_eq : sp' = 0 := by simp [sp', hble]
          omega
      have hsn' : StreakOk a (t + 1) sn' (-1) := by
        intro j hj
        by_cases ht104 : 104 ≤ t
        · have hble : Nat.ble 104 t = true := Nat.ble_eq.mpr ht104
          by_cases hmatch : (Nat.beq x (Nat.add px 2) && Nat.beq y (Nat.add py 2)) = true
          · have hsn_eq : sn' = sn + 1 := by simp [sn', hble, hmatch]
            rw [hsn_eq] at hj
            cases j with
            | zero =>
              have hw103 := hw 103 (by omega) (by omega)
              simp only [Bool.and_eq_true, Nat.beq_eq] at hmatch
              have hmx : x = px + 2 := hmatch.1
              have hmy : y = py + 2 := hmatch.2
              refine ⟨by omega, by omega, ?_⟩
              have hpos_t : (run t a).pos = ((x : Int) - ox, (y : Int) - oy) := Prod.ext s.posx s.posy
              have hpos_prev : (run (t - 104) a).pos = ((px : Int) - ox, (py : Int) - oy) := by
                simpa [p104, px, py, show t - 1 - 103 = t - 104 by omega] using hw103.2.2
              rw [show t + 1 - 1 - 0 = t by omega, hpos_t, hpos_prev]
              unfold plus; refine Prod.ext ?_ ?_ <;> omega
            | succ j =>
              have hprev := hsn j (by omega)
              refine ⟨by omega, by omega, ?_⟩
              rw [show t + 1 - 1 - (j + 1) = t - 1 - j by omega]
              exact hprev.2.2
          · have hsn_eq : sn' = 0 := by
              have hf' : (Nat.beq x (Nat.add px 2) && Nat.beq y (Nat.add py 2)) = false :=
                Bool.eq_false_iff.mpr hmatch
              simp [sn', hble, hf']
            omega
        · have hble : Nat.ble 104 t = false := Bool.eq_false_iff.mpr (fun h => ht104 (Nat.ble_eq.mp h))
          have hsn_eq : sn' = 0 := by simp [sn', hble]
          omega
      -- Prove WinOk for win' at t + 1
      have hw' : WinOk a ox oy (t + 1) (pushWin win x y) := by
        intro k hk hkt
        cases k with
        | zero =>
          rw [getWin_zero win x y hx.2 hy.2, unX_pack hx.2, unY_pack hx.2 hy.2]
          refine ⟨hx, hy, ?_⟩
          rw [show t + 1 - 1 - 0 = t by omega]
          exact Prod.ext s.posx s.posy
        | succ k =>
          rw [getWin_succ win x y k hx.2 hy.2 (by omega)]
          have prev := hw k (by omega) (by omega)
          rw [show t + 1 - 1 - (k + 1) = t - 1 - k by omega]
          exact prev
      -- Advance Shows to t + 1
      have s' : Shows ox oy
          (goX (cond (dark g (digit x y)) (Nat.mod (Nat.add d 3) 4) (Nat.mod (Nat.add d 1) 4)) x)
          (goY (cond (dark g (digit x y)) (Nat.mod (Nat.add d 3) 4) (Nat.mod (Nat.add d 1) 4)) y)
          (cond (dark g (digit x y)) (Nat.mod (Nat.add d 3) 4) (Nat.mod (Nat.add d 1) 4))
          (flipped g (digit x y)) (run (t + 1) a) := by
        rw [show run (t + 1) a = step (run t a) from run_succ t a]
        cases hd : dark g (digit x y)
        · simpa [hd] using s.step hx hy.1 (t := 1) (by rw [hd]; rfl)
        · simpa [hd] using s.step hx hy.1 (t := 3) (by rw [hd]; rfl)
      -- Now dispatch on n + 105 = t vs n + 105 > t
      intro n h1 h2 hlt hlo hhi
      by_cases heq : n + 105 = t
      · have ht105 : 105 ≤ t := by omega
        have htlast : t - 105 < last := by omega
        have hw104 := hw 104 (by omega) (by omega)
        have hpos_n : (run n a).pos = ((unX (getWin win 104) : Int) - ox, (unY (getWin win 104) : Int) - oy) := by
          simpa [show t - 1 - 104 = n by omega] using hw104.2.2
        have hinz : inZone26 ox oy (unX (getWin win 104)) (unY (getWin win 104)) = true := by
          rw [inZone26_iff, ← hpos_n]; exact ⟨hlo, hhi⟩
        have hcond : (Nat.ble 105 t && Nat.blt (Nat.sub t 105) last) = true := by
          simp [Nat.ble_eq, Nat.blt_eq, ht105, htlast]
        simp only [okVisit, hcond, hinz, Bool.cond_true, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hokv
        refine ⟨by omega, ?_⟩
        rcases hokv.2 with hge | hge
        · refine ⟨1, Or.inl rfl, fun j hj => ?_⟩
          have hr := hsp' (105 - j) (by omega)
          have hidx : t + 1 - 1 - (105 - j) = n + j := by omega
          rw [hidx] at hr
          simpa using hr.2.2
        · refine ⟨-1, Or.inr rfl, fun j hj => ?_⟩
          have hr := hsn' (105 - j) (by omega)
          have hidx : t + 1 - 1 - (105 - j) = n + j := by omega
          rw [hidx] at hr
          simpa using hr.2.2
      · exact ih s' hw' hsp' hsn' ok n (by omega) (by omega) hlt hlo hhi

theorem clean_node_settled {R : Grid.Record} {qx qy : Nat}
    (hone : Grid.one R qx qy = true)
    (hzc : zoneAndClear R qx qy = true)
    (hhigh : 31 ≤ along (-1) (-1) (placed R qx qy)) :
    (cleanNode (placed R qx qy)).Settled (.reasons (fun _ => ⟨R.finish, 0⟩) (fun _ => 0) 0) := by
  have hvalid : R.finish.Valid [placed R qx qy] := one_sound R qx qy hone
  have hqx : qx < 192 := by
    simp only [Grid.one, Bool.and_eq_true, decide_eq_true_eq] at hone
    exact hone.1.1
  have hinit : Shows R.x0 R.y0 R.x0 R.y0 0 (flipped 0 (digit qx qy)) (start [placed R qx qy]) :=
    one_mark R qx qy hqx
  unfold zoneAndClear at hzc
  simp only [Bool.and_eq_true] at hzc
  have hvisits := zoneLoop_sound (a := start [placed R qx qy]) (t := 0) (win := 0) (sp := 0) (sn := 0)
    hinit (fun _ _ h => by omega) (fun _ h => by omega) (fun _ h => by omega) hzc.1
  obtain ⟨_, x', y', d', g', hshows', hcl⟩ :=
    far_walk (fun _ _ => true) (fun _ => True) (fun _ _ _ => trivial) _ R.finish.time R.x0 R.y0 0
      (flipped 0 (digit qx qy)) (start [placed R qx qy]) hinit hzc.2
  have hcl_all := clearLoop_sound hshows' hcl
  have hclear26 : R.finish.Clear [placed R qx qy] 0 (-1) (-1) 26 := by
    unfold Finish.Clear
    match hh : R.finish.heading with
    | 0 =>
      refine Or.inr ⟨by decide, fun i hi => ?_⟩
      have h1 := hcl_all i hi; simp [hh] at h1
      have ha : R.finish.atStep [placed R qx qy] (0 + i) = (run i (run R.finish.time (start [placed R qx qy]))).pos := by
        unfold Finish.atStep; rw [Nat.zero_add, run_add]
      rw [ha]; omega
    | 1 =>
      refine Or.inl ⟨by decide, fun i hi => ?_⟩
      have h1 := hcl_all i hi; simp [hh] at h1
      have ha : R.finish.atStep [placed R qx qy] (0 + i) = (run i (run R.finish.time (start [placed R qx qy]))).pos := by
        unfold Finish.atStep; rw [Nat.zero_add, run_add]
      rw [ha]; exact h1
    | 2 =>
      refine Or.inr ⟨by decide, fun i hi => ?_⟩
      have h1 := hcl_all i hi; simp [hh] at h1
      have ha : R.finish.atStep [placed R qx qy] (0 + i) = (run i (run R.finish.time (start [placed R qx qy]))).pos := by
        unfold Finish.atStep; rw [Nat.zero_add, run_add]
      rw [ha]; omega
    | 3 =>
      refine Or.inr ⟨by decide, fun i hi => ?_⟩
      have h1 := hcl_all i hi; simp [hh] at h1
      have ha : R.finish.atStep [placed R qx qy] (0 + i) = (run i (run R.finish.time (start [placed R qx qy]))).pos := by
        unfold Finish.atStep; rw [Nat.zero_add, run_add]
      rw [ha]; omega
  have hclear31 : R.finish.Clear [placed R qx qy] 0 (-1) (-1) 31 := by
    unfold Finish.Clear
    match hh : R.finish.heading with
    | 0 =>
      refine Or.inr ⟨by decide, fun i hi => ?_⟩
      have h1 := hcl_all i hi; simp [hh] at h1
      have ha : R.finish.atStep [placed R qx qy] (0 + i) = (run i (run R.finish.time (start [placed R qx qy]))).pos := by
        unfold Finish.atStep; rw [Nat.zero_add, run_add]
      rw [ha]; exact h1
    | 1 =>
      refine Or.inl ⟨by decide, fun i hi => ?_⟩
      have h1 := hcl_all i hi; simp [hh] at h1
      have ha : R.finish.atStep [placed R qx qy] (0 + i) = (run i (run R.finish.time (start [placed R qx qy]))).pos := by
        unfold Finish.atStep; rw [Nat.zero_add, run_add]
      rw [ha]; omega
    | 2 =>
      refine Or.inr ⟨by decide, fun i hi => ?_⟩
      have h1 := hcl_all i hi; simp [hh] at h1
      have ha : R.finish.atStep [placed R qx qy] (0 + i) = (run i (run R.finish.time (start [placed R qx qy]))).pos := by
        unfold Finish.atStep; rw [Nat.zero_add, run_add]
      rw [ha]; exact h1
    | 3 =>
      refine Or.inr ⟨by decide, fun i hi => ?_⟩
      have h1 := hcl_all i hi; simp [hh] at h1
      have ha : R.finish.atStep [placed R qx qy] (0 + i) = (run i (run R.finish.time (start [placed R qx qy]))).pos := by
        unfold Finish.atStep; rw [Nat.zero_add, run_add]
      rw [ha]; exact h1
  have hoff : along (-1) (-1) (run (R.finish.time + 0) (start [placed R qx qy])).pos < 26 ∨
      30 < along (-1) (-1) (run (R.finish.time + 0) (start [placed R qx qy])).pos := by
    have h0 := hcl_all 0 (by omega)
    simp only [run, Nat.add_zero] at h0 ⊢
    match hh : R.finish.heading with
    | 0 | 2 | 3 => simp [hh] at h0; exact Or.inr (by omega)
    | 1 => simp [hh] at h0; exact Or.inl h0
  refine ⟨⟨by simp [cleanNode], ?_⟩, ?_⟩
  · intro g hg
    have : g = cleanSpan := by simpa [cleanNode] using hg
    subst this
    refine ⟨by decide, ?_, ?_⟩
    · intro y hy
      have : y = placed R qx qy := by simpa [cleanNode] using hy
      subst this
      simp [cleanSpan]; omega
    · intro d hd
      have hd0 : d = 0 := by
        have h1 := hd.1.2
        have h2 := hd.2
        simp [cleanSpan] at h1
        omega
      subst hd0
      simp [cleanSpan, Span.gap, Span.width]
  · intro a b hk
    have ha : a = [] := List.eq_nil_of_length_eq_zero hk.sizes.1
    subst ha
    rcases b with _ | ⟨d, bs⟩
    · have := hk.sizes.2; simp [cleanNode] at this
    · have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by
        have hlen := hk.sizes.2
        simp only [cleanNode, List.length_cons, List.length_nil] at hlen
        omega)
      subst hbs
      have hd0 : d = 0 := by
        have hk0 := hk.rest (cleanSpan, d) (by simp [cleanNode])
        have h1 := hk0.1.2
        have h2 := hk0.2
        simp [cleanSpan] at h1
        omega
      subst hd0
      refine ⟨?_, by simp [cleanNode, Node.frees], by simp [cleanNode, Node.frees],
              by simp [cleanNode, Node.frees], ?_, by simp [cleanNode, Node.others]⟩
      · intro l hl hor
        rcases hor with rfl | ⟨c, hc, _⟩
        · simpa [cleanNode] using hvalid
        · simp [cleanNode, Node.frees] at hc
      · intro g hg
        have : g = cleanSpan.gap 0 := by simpa [cleanNode, Node.others] using hg
        subst this
        refine ⟨⟨Or.inr rfl, Or.inr rfl⟩, by decide, by decide, by decide, by decide, ?_, ?_⟩
        · intro y hy
          have : y = placed R qx qy := by simpa [cleanNode] using hy
          subst this
          simp [cleanSpan, Span.gap, Span.width, Gap.On]; omega
        · refine ⟨?_, hclear26, hclear31, hoff⟩
          intro n hn hlo hhi
          have hn' : n < R.finish.time := by simpa [Halt.last] using hn
          exact hvisits n (by omega) (by show n + 105 < 0 + (R.finish.time + 106); omega) hn' hlo hhi

end Cert1
