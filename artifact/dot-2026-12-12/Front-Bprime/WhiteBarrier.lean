import PeriodicWordRealization
import UnitDiagonalExtremal

/-!
An eastward barrier in a white diagonal strip.

In relative coordinates x = p.1 - X, y = p.1 + p.2 - B the barrier comprises
0 ≤ x < n, 0 ≤ y ≤ n. We remember the board only on this rectangle.
Outside it on the west, we allow ANY time away, and any eastward re-entry
height of the correct parity. Each internal step is the actual ant rule.
Exiting the strip ends a branch successfully; escaping east within the
strip, or exhausting fuel, fails. A closed set of west-exit masks therefore
certifies a barrier for an *unbounded* time, not just one traced prefix.
-/

namespace LangtonsAnt.WhiteBarrier

def dx : Direction → Int
  | .north | .south => 0
  | .east => 1
  | .west => -1

def dy : Direction → Int
  | .north | .east => 1
  | .south | .west => -1

def idx (x y : Int) : Nat := 16 * x.toNat + y.toNat

def check (n : Nat) (good : Nat → Bool) :
    Nat → Nat → Int → Int → Direction → Bool
  | 0, _, _, _, _ => false
  | fuel+1, b, x, y, d =>
    if y < 0 ∨ (n : Int) < y then true
    else if x < 0 then good b
    else if (n : Int) ≤ x then false
    else
      let j := idx x y
      let e := turn (b.testBit j) d
      check n good fuel (b ^^^ 2^j) (x + dx e) (y + dy e) e

def closed (n fuel : Nat) (hs : List Int) (masks : List Nat) : Bool :=
  masks.all fun b => hs.all fun y => check n masks.contains fuel b 0 y .east

def LaunchSafe (n : Nat) (good : Nat → Bool) (hs : List Int) : Prop :=
  good 0 = true ∧ ∀ b, good b = true → ∀ y ∈ hs,
    ∃ fuel, check n good fuel b 0 y .east = true

theorem launchSafe_of_closed {n fuel : Nat} {hs : List Int} {masks : List Nat}
    (h0 : masks.contains 0 = true) (hc : closed n fuel hs masks = true) :
    LaunchSafe n masks.contains hs := by
  refine ⟨h0, ?_⟩
  intro b hb y hy
  simp only [closed, List.all_eq_true] at hc
  exact ⟨fuel, hc b (by simpa using hb) y hy⟩

/-- `X` and `B` are the (absolute) west and lower boundaries. -/
def InWindow (n : Nat) (X B : Int) (p : Point) : Prop :=
  X ≤ p.1 ∧ p.1 < X + n ∧ B ≤ weight p ∧ weight p ≤ B + n

def Agree (n : Nat) (X B : Int) (board : Board) (b : Nat) : Prop :=
  ∀ p, InWindow n X B p →
    board p = b.testBit (idx (p.1 - X) (weight p - B))

theorem idx_inj {n : Nat} (hn : n < 16) {X B : Int} {p q : Point}
    (hp : InWindow n X B p) (hq : InWindow n X B q)
    (he : idx (p.1 - X) (weight p - B) = idx (q.1 - X) (weight q - B)) :
    p = q := by
  simp only [InWindow, idx, weight] at hp hq he
  apply Prod.ext <;> omega

theorem agree_flip {n : Nat} {X B : Int} {board : Board} {b : Nat} {p : Point}
    (hn : n < 16) (ha : Agree n X B board b) (hp : InWindow n X B p) :
    Agree n X B (flip board p) (b ^^^ 2 ^ idx (p.1 - X) (weight p - B)) := by
  intro q hq
  have he : idx (p.1-X) (weight p-B) = idx (q.1-X) (weight q-B) ↔ q = p :=
    ⟨fun h => (idx_inj hn hp hq h).symm, fun h => by rw [h]⟩
  rw [Nat.testBit_xor, Nat.testBit_two_pow, ← ha q hq]
  by_cases h : q = p
  · subst q
    simp
  · simp [flip_other _ h, mt he.mp h]

theorem agree_left {n : Nat} {X B : Int} {board : Board} {b : Nat} {p : Point}
    (ha : Agree n X B board b) (hp : p.1 < X) :
    Agree n X B (flip board p) b := by
  intro q hq
  have hne : q ≠ p := by intro h; subst q; have := hq.1; omega
  rw [flip_other _ hne, ha q hq]

def Inv (n : Nat) (X B : Int) (good : Nat → Bool) (s : State) : Prop :=
  ∃ b fuel, Agree n X B s.board b ∧
    check n good fuel b (s.pos.1 - X) (weight s.pos - B) s.dir = true

theorem inv_bound {n : Nat} {X B : Int} {good : Nat → Bool} {s : State}
    (hinv : Inv n X B good s) (hy : B ≤ weight s.pos ∧ weight s.pos ≤ B + n) :
    s.pos.1 < X + n := by
  obtain ⟨b, fuel, _, hc⟩ := hinv
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    apply Classical.byContradiction; intro h
    rw [check, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)] at hc
    contradiction

theorem move_x (p : Point) (d : Direction) :
    (move p d).1 = p.1 + dx d := by
  cases d <;> simp [move, dx] <;> omega

theorem move_y (p : Point) (d : Direction) :
    weight (move p d) = weight p + dy d := by
  cases d <;> simp [move, weight, dy] <;> omega

theorem check_west {n : Nat} {good : Nat → Bool} {x y : Int}
    {d : Direction} {b f : Nat} (h : check n good f b x y d = true)
    (hx : x < 0) (hy : 0 ≤ y ∧ y ≤ n) :
    good b = true := by
  cases f with
  | zero => contradiction
  | succ f => rwa [check, ite_eq_right (by omega), ite_eq_left hx] at h

theorem inv_step {n : Nat} {X B : Int} {good : Nat → Bool} {s : State}
    {hs : List Int} (hn : n < 16) (hc : LaunchSafe n good hs)
    (hinv : Inv n X B good s) (hy : B ≤ weight s.pos ∧ weight s.pos ≤ B + n)
    (hy' : B ≤ weight (step s).pos ∧ weight (step s).pos ≤ B + n)
    (hentry : (step s).dir = .east → (step s).pos.1 = X →
      weight (step s).pos - B ∈ hs) :
    Inv n X B good (step s) := by
  have hx := inv_bound hinv hy
  obtain ⟨b, fuel, ha, hcheck⟩ := hinv
  by_cases hleft : s.pos.1 < X
  · have hgood := check_west hcheck (by omega) (by omega)
    have han : Agree n X B (step s).board b := agree_left ha hleft
    by_cases hnew : (step s).pos.1 < X
    · refine ⟨b, 1, han, ?_⟩
      rw [check, ite_eq_right (by omega), ite_eq_left (by omega)]
      exact hgood
    · have hcross : (step s).dir = .east ∧ (step s).pos.1 = X := by
        simp only [step, move_x] at hnew ⊢
        cases hd : turn (s.board s.pos) s.dir <;>
          rw [hd] at hnew <;> simp [dx] at hnew ⊢ <;> omega
      obtain ⟨f,hf⟩ := hc.2 b hgood _ (hentry hcross.1 hcross.2)
      exact ⟨b, f, han, by rw [hcross.1, hcross.2, Int.sub_self]; exact hf⟩
  · have hw : InWindow n X B s.pos := ⟨by omega, hx, hy⟩
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      rw [check, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at hcheck
      refine ⟨_, fuel, agree_flip hn ha hw, ?_⟩
      simp only [step, move_x, move_y, ha s.pos hw]
      rw [show ∀ a b c : Int, a + b - c = a - c + b from by intros; omega]
      rw [show ∀ a b c : Int, a + b - c = a - c + b from by intros; omega]
      exact hcheck

def Covers (n : Nat) (B : Int) (s : State) (hs : List Int) : Prop :=
  ∀ y : Int, B < y → y ≤ B + n → (y+1) % 2 = axisParity s → y-B ∈ hs

/-- An initially white window and a bound on the layer are enough. There is
no restriction on the board outside the window, not even finite support. -/
theorem confined {n : Nat} {X B : Int} {s : State} {good : Nat → Bool}
    {hs : List Int} (hn : n < 16) (hc : LaunchSafe n good hs)
    (hcover : Covers n B s hs) (hwest : s.pos.1 < X)
    (hwhite : ∀ p, InWindow n X B p → s.board p = false)
    (hstrip : ∀ t, B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B + n) :
    ∀ t, (run s t).pos.1 < X + n := by
  have hh : ∀ t, Inv n X B good (run s t) := by
    intro t
    induction t with
    | zero =>
      have h0 := hstrip 0
      rw [run_zero] at h0 ⊢
      refine ⟨0, 1, ?_, ?_⟩
      · intro p hp
        simp [hwhite p hp]
      · rw [check, ite_eq_right (by omega), ite_eq_left (by omega)]
        exact hc.1
    | succ t ih =>
      apply inv_step hn hc ih (hstrip t) (hstrip (t+1))
      intro hd _
      have ht := hstrip t
      have hp : weight (step (run s t)).pos = weight (run s t).pos + 1 := by
        change weight (move (run s t).pos (step (run s t)).dir) = _
        rw [hd, move_y]; rfl
      apply hcover (weight (step (run s t)).pos) (by omega) (hstrip (t+1)).2
      have he := axisParity_run s (t+1)
      rw [run_succ, axisParity, hd] at he
      exact he
  exact fun t => inv_bound (hh t) (hstrip t)

theorem white_east {s : State} (hs : FiniteSupport s.board) :
    ∃ X : Int, s.pos.1 < X ∧ ∀ p : Point, X ≤ p.1 → s.board p = false := by
  obtain ⟨cells, hcells⟩ := hs
  have le : ∃ a : Int, ∀ p ∈ cells, p.1 < a := by
    clear hcells
    induction cells with
    | nil => exact ⟨0, by simp⟩
    | cons q qs ih =>
      obtain ⟨a, ha⟩ := ih
      refine ⟨max (q.1 + 1) a, ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with h | h
      · subst p; omega
      · have := ha p h; omega
  obtain ⟨a,ha⟩ := le
  refine ⟨max (s.pos.1 + 1) a, by omega, ?_⟩
  intro p hp
  cases hb : s.board p with
  | false => rfl
  | true => have := ha p (hcells p hb); omega

def BlocksEast (n : Nat) : Prop :=
  ∀ s : State, FiniteSupport s.board → ∀ B : Int,
    (∀ t, B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B + n) →
    ∃ X : Int, ∀ t, (run s t).pos.1 < X

theorem blocksEast_of_launch {n : Nat} (hn : n < 16)
    (h : ∀ (s : State) (B : Int), ∃ good hs, LaunchSafe n good hs ∧ Covers n B s hs) :
    BlocksEast n := by
  intro s hf B hb
  obtain ⟨X,hx,hw⟩ := white_east hf
  obtain ⟨good,hs,hg,hc⟩ := h s B
  exact ⟨X+n, confined hn hg hc hx (fun p hp => hw p hp.1) hb⟩

theorem consistent_drift_width {n : Nat} (hblock : BlocksEast n) {P : Nat} {w : Nat → Bool}
    (hc : ConsistentWord P w) (hx : 0 < (wordDrift P w).1)
    (hd : (wordDrift P w).1 + (wordDrift P w).2 = 0) :
    (n : Int) < layerWidth P w := by
  have hP : 0 < P := by
    cases P with
    | zero => simp [wordDrift, wordPos, wordTrace] at hx
    | succ => omega
  apply Classical.byContradiction
  intro hw
  unfold layerWidth at hw
  have hs : ∀ t, botLayer P w ≤ weight (run (wordRealization P w) t).pos ∧
      weight (run (wordRealization P w) t).pos ≤ botLayer P w + n := by
    intro t
    rw [hc.realization_run hP]
    change botLayer P w ≤ weight (wordPos (repeatWord P w) (P*(2*P)+t)) ∧
      weight (wordPos (repeatWord P w) (P*(2*P)+t)) ≤ _
    rw [repeatWord_position hc.1]
    have hlt := Nat.mod_lt (P*(2*P) + t) hP
    have hi := layer_le_topLayer (w := w) hlt
    have lo := botLayer_le_layer (w := w) hlt
    have hp : wordPos (repeatWord P w) ((P*(2*P)+t)%P) = wordPos w ((P*(2*P)+t)%P) :=
      congrArg Prod.fst (repeatWord_trace w (Nat.le_of_lt hlt))
    have hv : (wordDrift P w).2 = -(wordDrift P w).1 := by omega
    rw [hp]
    simp only [layer, weight, addPoint, scalePoint, hv, Int.mul_neg] at lo hi ⊢
    omega
  obtain ⟨X,hX⟩ := hblock _ (wordRealization_finite P w) _ hs
  let s := wordRealization P w
  have hg : ∀ k : Nat, s.pos.1 + k ≤ (run s (P*k)).pos.1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have he := congrArg Prod.fst ((hc.realization_highway hP) (P*k) (Nat.zero_le _)).1
      change (run s (P*k+P)).pos.1 = (run s (P*k)).pos.1 + (wordDrift P w).1 at he
      rw [Nat.mul_succ]
      omega
  let k := (X - s.pos.1).toNat
  have h1 := hg k
  have h2 : (run s (P*k)).pos.1 < X := hX _
  unfold k at h1 h2
  omega

end LangtonsAnt.WhiteBarrier
