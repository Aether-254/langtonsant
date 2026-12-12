import RecordThirty

/-!
A second, larger search at the record front. Coordinates are shifted
by 31, and the bit index groups cells by x+y. The high bits therefore
record exactly the part of the board at or above the starting level.
The only search shortcut is proved independently, using the same
checker with that shortcut disabled.
-/
namespace LangtonsAnt.RecordFront.Gated

set_option exponentiation.threshold 8192

def roof : Nat := 0x38000000000000002c000000000000000800000000000000140000000

/-- A common upper half-plane after the fast first pair of levels.
The timing and spatial conditions ensure that an early re-entry must
lie among the 45 points checked in `entry_table`. -/
def gate (speed t r x y bits : Nat) : Bool :=
  r == 2 && Nat.ble (x+y+1) 62 && speed == 35 &&
  Nat.ble (x+y) (t+6) && Nat.ble (x+12) t && Nat.ble (y+12) t &&
  (bits >>> 3968) == roof

def check (enabled : Bool) (speed cap : Nat) : Nat → Nat → Nat → Nat → Nat → Direction → Nat → Nat → Bool
  | 0, _, _, _, _, _, _, _ => false
  | fuel+1, t, r, x, y, d, used, bits =>
    if Nat.ble (speed*r+x+y) (t+2*r+62) then true
    else if Nat.ble (62+2*r) (x+y) then Nat.ble (r+1) cap && check enabled speed cap fuel t (r+1) x y d used bits
    else if enabled && gate speed t r x y bits then true
    else if Nat.ble 1 x && Nat.ble x 61 && Nat.ble 1 y && Nat.ble y 61 then
      let j := 64*(x+y)+x
      let go := fun c =>
        let e := turn c d
        check enabled speed cap fuel (t+1) r (mx x e) (my y e) e
          (used ||| 2 ^ j) (put bits j (!c))
      if Nat.ble 62 (x+y) || used.testBit j then go (bits.testBit j) else go false && go true
    else false

def X (p : Point) := (p.1 + 31).toNat
def Y (p : Point) := (p.2 + 31).toNat
def slot (p : Point) := 64 * (X p + Y p) + X p

def Box (p : Point) : Prop := -31 ≤ p.1 ∧ p.1 ≤ 31 ∧ -31 ≤ p.2 ∧ p.2 ≤ 31

theorem slot_inj {p q : Point} (hp : Box p) (hq : Box q)
    (he : slot p = slot q) : p = q := by
  simp only [slot, X, Y, Box] at he hp hq
  apply Prod.ext <;> omega

def Agree (b : Board) (used bits : Nat) : Prop :=
  ∀ p, Box p → (0 ≤ weight p ∨ used.testBit (slot p) = true) →
    b p = bits.testBit (slot p)

theorem agree_put {b : Board} {used bits : Nat} (h : Agree b used bits)
    {p : Point} (hp : Box p) (v : Bool) :
    Agree (fun q => if q = p then v else b q)
      (used ||| 2 ^ slot p) (put bits (slot p) v) := by
  intro q hq hk
  by_cases he : q = p
  · subst q
    cases v <;> simp [put, Nat.testBit_xor, Nat.testBit_or]
  · have hne : slot p ≠ slot q := fun hs => he (slot_inj hp hq hs).symm
    simp only [Nat.testBit_or, Nat.testBit_two_pow_of_ne hne, Bool.or_false] at hk
    cases v <;> simp [put, Nat.testBit_xor, Nat.testBit_or,
      Nat.testBit_two_pow_of_ne hne, he, h q hq hk]

theorem agree_flip {s : State} {used bits : Nat} (h : Agree s.board used bits)
    (hp : Box s.pos) : Agree (step s).board
      (used ||| 2 ^ slot s.pos) (put bits (slot s.pos) (!s.board s.pos)) := by
  have hh := agree_put h hp (!s.board s.pos)
  have he : (step s).board = fun q => if q = s.pos then !s.board s.pos else s.board q := by
    funext q
    by_cases hx : q = s.pos <;> simp [step, flip, hx]
  rw [he]
  exact hh

theorem move_box {p : Point} (hp : Box p)
    (hi : 1 ≤ X p ∧ X p ≤ 61 ∧ 1 ≤ Y p ∧ Y p ≤ 61) (d : Direction) :
    Box (move p d) ∧ X (move p d) = mx (X p) d ∧ Y (move p d) = my (Y p) d := by
  cases d <;> simp only [Box, X, Y, move, mx, my] at * <;>
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, ?_, ?_⟩ <;> first | trivial | omega

def GateSound (enabled : Bool) : Prop :=
  ∀ {s : State} {speed cap t r used bits : Nat}, r ≤ cap → Box s.pos →
    axisParity s = 0 → Agree s.board used bits →
    (enabled && gate speed t r (X s.pos) (Y s.pos) bits) = true → Delay speed cap t r s

theorem check_sound {enabled : Bool} (hg : GateSound enabled) {speed cap fuel t r : Nat} {s : State} {used bits : Nat}
    (hr : r ≤ cap) (hp : Box s.pos) (ha : Agree s.board used bits)
    (hax : axisParity s = 0)
    (hc : check enabled speed cap fuel t r (X s.pos) (Y s.pos) s.dir used bits = true) :
    Delay speed cap t r s := by
  induction fuel generalizing t r s used bits with
  | zero => contradiction
  | succ fuel ih =>
    have hxy : (X s.pos : Int) + Y s.pos = weight s.pos + 62 := by
      unfold X Y weight; unfold Box at hp; omega
    rw [check] at hc
    split at hc
    · rename_i h
      rw [Nat.ble_eq] at h
      refine ⟨r, Nat.le_refl _, hr, ?_⟩
      intro n hn
      have := weight_run s n
      omega
    split at hc
    · rw [Bool.and_eq_true, Nat.ble_eq] at hc
      obtain ⟨k, hk, hu, h⟩ := ih hc.1 hp ha hax hc.2
      exact ⟨k, by omega, hu, h⟩
    rename_i hlt
    rw [Nat.ble_eq] at hlt
    split at hc
    · exact hg hr hp hax ha (by assumption)
    split at hc
    · rename_i hbox
      simp only [Bool.and_eq_true, Nat.ble_eq] at hbox
      obtain ⟨hp', hx, hy⟩ := move_box hp
        ⟨hbox.1.1.1, hbox.1.1.2, hbox.1.2, hbox.2⟩ (turn (s.board s.pos) s.dir)
      have hc' : check enabled speed cap fuel (t+1) r (X (step s).pos) (Y (step s).pos)
          (step s).dir (used ||| 2 ^ slot s.pos) (put bits (slot s.pos) (!s.board s.pos)) = true := by
        simp only [step, hx, hy, slot]
        dsimp only at hc
        split at hc
        · rename_i hk
          rw [Bool.or_eq_true, Nat.ble_eq] at hk
          have hb := ha s.pos hp (by
            rcases hk with h | h
            · left; omega
            · exact .inr h)
          unfold slot at hb
          rw [hb]
          exact hc
        · rw [Bool.and_eq_true] at hc
          cases hcol : s.board s.pos
          · exact hc.1
          · exact hc.2
      obtain ⟨k, hk, hu, h⟩ := ih hr hp' (agree_flip ha hp) ((axisParity_run s 1).trans hax) hc'
      refine ⟨k, hk, hu, ?_⟩
      intro n hn
      cases n with
      | zero => rw [run_zero] at hn; omega
      | succ n =>
        rw [Nat.add_comm n 1, run_add] at hn
        have := h n hn
        omega
    · contradiction

theorem disabled : GateSound false := by
  intro _ _ _ _ _ _ _ _ _ _ _ h
  contradiction

set_option maxHeartbeats 5000000 in
theorem entry_table : ∀ i : Fin 45,
    check false 7 2 16 0 2 (i.val + 9) (53-i.val) .north 0 (roof <<< 3968) = true := by
  decide +kernel

theorem upward_displacement (s : State) (m : Nat) :
    (run s m).pos.1 ≤ s.pos.1 + m ∧ (run s m).pos.2 ≤ s.pos.2 + m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he : (run s (m+1)).pos = move (run s m).pos (run s (m+1)).dir := rfl
    rw [he]
    cases (run s (m+1)).dir <;> simp only [move] <;> constructor <;> omega

/-- A run starting below zero cannot modify the upper board before
its first return. On our parity the return heading is north. -/
theorem reentry {s : State} {used bits m : Nat} (ha : Agree s.board used bits)
    (hbits : bits >>> 3968 = roof) (hax : axisParity s = 0)
    (hneg : weight s.pos < 0)
    (hm : 0 ≤ weight (run s m).pos) (hf : ∀ k, k < m → weight (run s k).pos < 0) :
    weight (run s m).pos = 0 ∧ (run s m).dir = .north ∧
      Agree (run s m).board 0 (roof <<< 3968) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k+1 := by
    have := weight_run s m
    exact ⟨m-1, by omega⟩
  have hp := hf k (by omega)
  have hstep : weight (run s (k+1)).pos ≤ weight (run s k).pos + 1 :=
    weight_step (run s k)
  have hw : weight (run s (k+1)).pos = 0 := by omega
  refine ⟨hw, ?_, ?_⟩
  · have he : (run s (k+1)).pos = move (run s k).pos (run s (k+1)).dir := rfl
    have hd := (axisParity_run s (k+1)).trans hax
    unfold axisParity at hd
    rw [hw] at hd
    rw [he] at hw
    cases hc : (run s (k+1)).dir <;> rw [hc] at hd hw <;>
      simp only [move, weight, Direction.horizontal, Bool.false_eq_true, ↓reduceIte] at hd hw hp <;>
      first | rfl | omega
  · intro p hx hk
    have h0 : 0 ≤ weight p := hk.resolve_right (by simp)
    have hu : ∀ i, i < k+1 → (run s i).pos ≠ p := by
      intro i hi he
      have := hf i hi
      rw [he] at this
      omega
    have hi : 3968 ≤ slot p := by
      simp only [Box, weight, slot, X, Y] at h0 hx ⊢
      omega
    rw [no_visit _ _ _ hu, ha p hx (.inl h0), Nat.testBit_shiftLeft, decide_eq_true hi,
      Bool.true_and, ← hbits, Nat.testBit_shiftRight, Nat.add_sub_of_le hi]

theorem enabled_sound : GateSound true := by
  intro s speed cap t r used bits hr hp hax ha h
  simp only [gate, Bool.true_and, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨rfl, hn⟩, rfl⟩, he⟩, hx⟩, hy⟩, hb⟩ := h
  refine ⟨2, Nat.le_refl 2, hr, ?_⟩
  intro n htop
  obtain ⟨m, hm, hf⟩ := exists_least
    (p := fun i => 0 ≤ weight (run s i).pos) (n+1) n (by omega) (by omega)
  have hmn : m ≤ n :=
    Nat.le_of_not_lt (fun hgt => hf n hgt (by omega))
  have hw := weight_run s m
  have hcoord : (X s.pos:Int) = s.pos.1 + 31 ∧ (Y s.pos:Int) = s.pos.2 + 31 := by
    unfold X Y; unfold Box at hp; constructor <;> omega
  have hneg : weight s.pos < 0 := by unfold weight; omega
  obtain ⟨heq, hdir, hagree⟩ := reentry ha hb hax hneg hm
    (fun i hi => Int.lt_of_not_ge (hf i hi))
  have hlast : 4 ≤ weight (run (run s m) (n-m)).pos := by
    rw [← run_add, Nat.add_sub_of_le hmn]
    omega
  by_cases hlate : 66 ≤ t+m
  · have := weight_run (run s m) (n-m)
    omega
  have hw' : (run s m).pos.1 + (run s m).pos.2 = 0 := heq
  have hdisp := upward_displacement s m
  let i : Fin 45 := ⟨((run s m).pos.1 + 22).toNat, by omega⟩
  have hi : i.val = ((run s m).pos.1 + 22).toNat := rfl
  have htab := entry_table i
  rw [show i.val+9 = X (run s m).pos by unfold X; omega,
      show 53-i.val = Y (run s m).pos by unfold Y; omega, ← hdir] at htab
  obtain ⟨k, hk, hu, hd⟩ := check_sound disabled (by decide)
    (by unfold Box; exact ⟨by omega, by omega, by omega, by omega⟩)
    hagree ((axisParity_run s m).trans hax) htab
  have hdelay := hd (n-m) (by omega)
  unfold weight at hw
  omega

/-- Every completion of a partial board at the word origin meets a delay. -/
def Valid (speed cap used bits : Nat) : Prop :=
  ∀ b, Agree b used bits → Delay speed cap 0 1 ⟨b, (0,0), .north⟩

theorem valid_of_check {speed cap used bits fuel : Nat} (hp : 1 ≤ cap)
    (h : check true speed cap fuel 0 1 31 31 .north used bits = true) :
    Valid speed cap used bits := by
  intro b hb
  exact check_sound enabled_sound (s := ⟨b, (0,0), .north⟩) hp (by change Box (0,0); unfold Box; decide +kernel) hb rfl h

/-- Split only the color at p; there is no independence assumption. -/
theorem valid_split {speed cap used bits : Nat} (p : Point) (hp : Box p)
    (hf : Valid speed cap (used ||| 2 ^ slot p) (put bits (slot p) false))
    (ht : Valid speed cap (used ||| 2 ^ slot p) (put bits (slot p) true)) :
    Valid speed cap used bits := by
  intro b hb
  have ha := agree_put hb hp (b p)
  have he : (fun q => if q = p then b p else b q) = b := by
    funext q
    by_cases h : q = p <;> simp [h]
  rw [he] at ha
  cases hcol : b p
  · rw [hcol] at ha; exact hf b ha
  · rw [hcol] at ha; exact ht b ha

end LangtonsAnt.RecordFront.Gated
