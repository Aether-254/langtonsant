import DiagonalStripVisits

/-!
Directional visit budgets from fresh cones. A site carries one unit of
credit precisely when its current colour permits an upper corner. When
a straight crossing occurs its credit is replenished. Counting the two
upper edges separately gives a factor three, rather than charging twice
to two unrestricted visit counts.
-/
namespace LangtonsAnt.DiagonalStrip.Ports

def up : Direction → Bool
  | .north | .east => true
  | .south | .west => false

def hit (s : State) (p : Point) (incoming rising : Bool) : Nat :=
  if s.pos = p ∧ up (if incoming then s.dir else (step s).dir) = rising then 1 else 0

def count (s : State) (p : Point) (incoming rising : Bool) : Nat → Nat
  | 0 => 0
  | t+1 => count s p incoming rising t + hit (run s t) p incoming rising

def credit (s : State) (p : Point) : Nat := if s.board p = upperColor s p then 1 else 0

def nextUp (s : State) (p : Point) : Point :=
  if upperColor s p then move p .east else move p .north

def prevUp (s : State) (p : Point) : Point :=
  if upperColor s p then move p .north else move p .east

private theorem fixed_color (s : State) (p : Point) (t : Nat) :
    upperColor (run s t) p = upperColor s p := by simp [upperColor,axisParity_run]

private theorem here_color (s : State) :
    upperColor s s.pos = !s.dir.horizontal := by
  unfold upperColor axisParity
  cases hd : s.dir.horizontal <;> simp <;> omega

theorem token_step (s : State) (p : Point) :
    hit s p true true + credit (step s) p ≤
      2 * hit s p false true + hit s p true false + credit s p ∧
    hit s p false false + credit (step s) p ≤
      hit s p false true + 2 * hit s p true false + credit s p := by
  have hsame : upperColor (step s) p = upperColor s p := fixed_color s p 1
  unfold credit
  rw [hsame]
  by_cases hp : s.pos = p
  · subst p
    rw [here_color]
    cases hd : s.dir <;> cases hb : s.board s.pos <;>
      simp [hit,step,hd,hb,turn,Direction.right,Direction.left,Direction.horizontal,up]
  · have he : (step s).board p = s.board p := flip_other _ (Ne.symm hp)
    simp [he,hit,hp]

theorem token_bound (s : State) (p : Point) (n : Nat) :
    count s p true true n + credit (run s n) p ≤
      2 * count s p false true n + count s p true false n + credit s p ∧
    count s p false false n + credit (run s n) p ≤
      count s p false true n + 2 * count s p true false n + credit s p := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have := token_step (run s n) p
    simp only [count,run_succ]
    omega

private theorem next_hit (s : State) (p : Point) :
    hit s p false true ≤ hit (step s) (nextUp s p) true true := by
  by_cases hp : s.pos = p
  · subst p
    unfold nextUp
    rw [here_color]
    cases hd : s.dir <;> cases hb : s.board s.pos <;>
      simp [hit,step,hd,hb,turn,Direction.right,Direction.left,Direction.horizontal,up]
  · simp [hit,hp]

private theorem prev_hit (s : State) (p : Point) :
    hit (step s) p true false ≤ hit s (prevUp (step s) p) false false := by
  by_cases hp : (step s).pos = p
  · subst p
    unfold prevUp
    rw [here_color]
    have hmove : (step s).pos = move s.pos (step s).dir := rfl
    unfold hit
    rw [hmove]
    cases hd : (step s).dir <;> simp [up,Direction.horizontal,move] <;> omega
  · simp [hit,hp]

theorem next_count (s : State) (p : Point) (n : Nat) :
    count s p false true n ≤ count s (nextUp s p) true true (n+1) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have h := next_hit (run s n) p
    have he : nextUp (run s n) p = nextUp s p := by rw [nextUp,nextUp,fixed_color]
    rw [he] at h
    exact Nat.add_le_add ih h

theorem prev_count (s : State) (p : Point) (n : Nat) (hp : s.pos ≠ p) :
    count s p true false (n+1) ≤ count s (prevUp s p) false false n := by
  induction n with
  | zero => simp [count,hit,hp]
  | succ n ih =>
    have h := prev_hit (run s n) p
    have he : prevUp (step (run s n)) p = prevUp s p := by
      change prevUp (run s (n+1)) p = _
      rw [prevUp,prevUp,fixed_color]
    rw [he] at h
    exact Nat.add_le_add ih h

def FreshCone (s : State) (p : Point) (d : Nat) : Prop :=
  ∀ q : Point, p.1 ≤ q.1 → p.2 ≤ q.2 → weight q ≤ weight p + d →
    s.pos ≠ q ∧ s.board q = false

def Ceiling (s : State) (p : Point) (d : Nat) : Prop :=
  ∀ t, p.1 ≤ (run s t).pos.1 → p.2 ≤ (run s t).pos.2 →
    weight (run s t).pos ≤ weight p + d

/-- The Boolean parameter says that this site's upper corner reads black,
so an initially white site supplies no spare corner. -/
def budget : Nat → Bool → Nat
  | 0,c => if c then 0 else 1
  | d+1,c => 3 * budget d (!c) + (if c then 0 else 1)

private theorem next_data (s : State) (p : Point) :
    p.1 ≤ (nextUp s p).1 ∧ p.2 ≤ (nextUp s p).2 ∧
      weight (nextUp s p) = weight p+1 := by
  unfold nextUp
  split <;> simp [weight,move] <;> omega

private theorem prev_data (s : State) (p : Point) :
    p.1 ≤ (prevUp s p).1 ∧ p.2 ≤ (prevUp s p).2 ∧
      weight (prevUp s p) = weight p+1 := by
  unfold prevUp
  split <;> simp [weight,move] <;> omega

private theorem color_shift (s : State) {p q : Point} (hw : weight q = weight p + 1) :
    upperColor s q = !upperColor s p := by
  apply Bool.eq_iff_iff.mpr
  simp only [upperColor,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
  unfold axisParity
  omega

private theorem zero_count {s : State} {p q : Point} (hc : Ceiling s p 0)
    (h : p.1 ≤ q.1 ∧ p.2 ≤ q.2 ∧ weight q = weight p+1)
    (u v : Bool) (n : Nat) : count s q u v n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hne : (run s n).pos ≠ q := by
      intro he
      have hh := hc n
      rw [he] at hh
      have := hh h.1 h.2.1
      omega
    rw [count,ih]
    simp [hit,hne]

private theorem arrive_charge (s : State) (p : Point) (n : Nat) (hp : s.pos ≠ p) :
    count s p true false n ≤ count s (prevUp s p) false false n := by
  cases n with
  | zero => simp [count]
  | succ n =>
    have h := prev_count s p n hp
    rw [show count s (prevUp s p) false false (n+1) =
      count s (prevUp s p) false false n + hit (run s n) (prevUp s p) false false by rfl]
    omega

/-- Counts both inward-facing directed ports, independently of the
trajectory's duration. This is a local cone estimate, not periodicity. -/
theorem fresh_bound {s : State} {p : Point} {d : Nat} (hc : Ceiling s p d)
    (hf : FreshCone s p d) (n : Nat) :
    count s p true true n ≤ budget d (upperColor s p) ∧
    count s p false false n ≤ budget d (upperColor s p) := by
  induction d generalizing p n with
  | zero =>
    obtain ⟨hpos,hwhite⟩ := hf p (Int.le_refl _) (Int.le_refl _) (by omega)
    have hn := next_count s p n
    have hp := arrive_charge s p n hpos
    rw [zero_count hc (next_data s p)] at hn
    rw [zero_count hc (prev_data s p)] at hp
    have hb := token_bound s p n
    have he : credit s p = budget 0 (upperColor s p) := by
      unfold credit
      rw [hwhite]
      cases upperColor s p <;> rfl
    omega
  | succ d ih =>
    obtain ⟨hpos,hwhite⟩ := hf p (Int.le_refl _) (Int.le_refl _) (by omega)
    have hq (q : Point) (h : p.1 ≤ q.1 ∧ p.2 ≤ q.2 ∧ weight q = weight p+1) (m : Nat) :
        count s q true true m ≤ budget d (!upperColor s p) ∧
        count s q false false m ≤ budget d (!upperColor s p) := by
      rw [←color_shift s h.2.2]
      apply ih
      · intro i hx hy
        have := hc i (by omega) (by omega)
        omega
      · intro r hx hy hw
        exact hf r (by omega) (by omega) (by omega)
    have hn := Nat.le_trans (next_count s p n) (hq _ (next_data s p) _).1
    have hp := Nat.le_trans (arrive_charge s p n hpos) (hq _ (prev_data s p) _).2
    have hb := token_bound s p n
    have he : credit s p = (if upperColor s p then 0 else 1) := by
      unfold credit
      rw [hwhite]
      cases upperColor s p <;> rfl
    rw [budget]
    omega

#print axioms token_bound
#print axioms fresh_bound

end LangtonsAnt.DiagonalStrip.Ports
