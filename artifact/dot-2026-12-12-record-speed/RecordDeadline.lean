import RecordPair

/-!
A certificate for a path-dependent delay at the advancing white front.
All unknown colors branch on first read. Coordinates are shifted by 15 to
make the small window executable with natural arithmetic. Failure at the
window boundary or when fuel runs out makes the check conservative.
-/
namespace LangtonsAnt.RecordFront

def put (bits j : Nat) (v : Bool) : Nat :=
  let b := bits ||| 2^j
  if v then b else b ^^^ 2^j

def mx (x : Nat) : Direction → Nat
 | .east => x+1
 | .west => x-1
 | _ => x

def my (y : Nat) : Direction → Nat
 | .north => y+1
 | .south => y-1
 | _ => y

def check (speed cap : Nat) : Nat → Nat → Nat → Nat → Nat → Direction → Nat → Nat → Bool
  | 0, _, _, _, _, _, _, _ => false
  | fuel+1, t, r, x, y, d, used, bits =>
    if Nat.ble (speed*r+x+y) (t+2*r+30) then true
    else if Nat.ble (30+2*r) (x+y) then Nat.ble (r+1) cap && check speed cap fuel t (r+1) x y d used bits
    else if Nat.ble 1 x && Nat.ble x 30 && Nat.ble 1 y && Nat.ble y 30 then
      let j := 32*x+y
      let go := fun c =>
        let e := turn c d
        check speed cap fuel (t+1) r (mx x e) (my y e) e
          (used ||| 2 ^ j) (put bits j (!c))
      if Nat.ble 30 (x+y) || used.testBit j then go (bits.testBit j) else go false && go true
    else false

def X (p : Point) := (p.1 + 15).toNat
def Y (p : Point) := (p.2 + 15).toNat
def slot (p : Point) := 32 * X p + Y p

def Box (p : Point) : Prop := -15 ≤ p.1 ∧ p.1 ≤ 16 ∧ -15 ≤ p.2 ∧ p.2 ≤ 16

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
    (hi : 1 ≤ X p ∧ X p ≤ 30 ∧ 1 ≤ Y p ∧ Y p ≤ 30) (d : Direction) :
    Box (move p d) ∧ X (move p d) = mx (X p) d ∧ Y (move p d) = my (Y p) d := by
  cases d <;> simp only [Box, X, Y, move, mx, my] at * <;>
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, ?_, ?_⟩ <;> first | trivial | omega

theorem weight_step (s : State) : weight (step s).pos ≤ weight s.pos + 1 := by
  change weight (move s.pos (turn (s.board s.pos) s.dir)) ≤ _
  cases turn (s.board s.pos) s.dir <;> simp only [move, weight] <;> omega

theorem weight_run (s : State) (n : Nat) :
    weight (run s n).pos ≤ weight s.pos + (n:Int) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [run_succ]
    have := weight_step (run s n)
    omega

/-- Some pair k, not necessarily the first, misses its strict deadline. -/
def Delay (speed cap t r : Nat) (s : State) : Prop :=
  ∃ k, r ≤ k ∧ k ≤ cap ∧ ∀ n : Nat,
    2 * (k:Int) ≤ weight (run s n).pos → speed * k ≤ t + n

theorem check_sound {speed cap fuel t r : Nat} {s : State} {used bits : Nat}
    (hr : r ≤ cap) (hp : Box s.pos) (ha : Agree s.board used bits)
    (hc : check speed cap fuel t r (X s.pos) (Y s.pos) s.dir used bits = true) :
    Delay speed cap t r s := by
  induction fuel generalizing t r s used bits with
  | zero => contradiction
  | succ fuel ih =>
    have hxy : (X s.pos : Int) + Y s.pos = weight s.pos + 30 := by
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
      obtain ⟨k, hk, hu, h⟩ := ih hc.1 hp ha hc.2
      exact ⟨k, by omega, hu, h⟩
    rename_i hlt
    rw [Nat.ble_eq] at hlt
    split at hc
    · rename_i hbox
      simp only [Bool.and_eq_true, Nat.ble_eq] at hbox
      obtain ⟨hp', hx, hy⟩ := move_box hp
        ⟨hbox.1.1.1, hbox.1.1.2, hbox.1.2, hbox.2⟩ (turn (s.board s.pos) s.dir)
      have hc' : check speed cap fuel (t+1) r (X (step s).pos) (Y (step s).pos)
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
      obtain ⟨k, hk, hu, h⟩ := ih hr hp' (agree_flip ha hp) hc'
      refine ⟨k, hk, hu, ?_⟩
      intro n hn
      cases n with
      | zero => rw [run_zero] at hn; omega
      | succ n =>
        rw [Nat.add_comm n 1, run_add] at hn
        have := h n hn
        omega
    · contradiction

/-- Every completion of a partial board at the word origin meets a delay. -/
def Valid (speed cap used bits : Nat) : Prop :=
  ∀ b, Agree b used bits → Delay speed cap 0 1 ⟨b, (0,0), .north⟩

theorem valid_of_check {speed cap used bits fuel : Nat} (hp : 1 ≤ cap)
    (h : check speed cap fuel 0 1 15 15 .north used bits = true) :
    Valid speed cap used bits := by
  intro b hb
  exact check_sound (s := ⟨b, (0,0), .north⟩) hp (by change Box (0,0); unfold Box; decide +kernel) hb h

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

end LangtonsAnt.RecordFront

