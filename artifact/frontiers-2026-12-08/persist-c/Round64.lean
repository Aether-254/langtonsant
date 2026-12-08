/-
  Round64.lean -- Round 64 kernel contribution (track C).

  Goal: close (R1a')/(R1b') of the r = 1 case and derive the unconditional
  kernel theorem

      CycleThroughAlpha s alpha -> mult s N alpha <= 2

  where `CycleThroughAlpha` is the graph-theoretic content of "the used graph
  has a unique simple cycle and that cycle uses the directed arc alpha".
-/
import Round63

namespace LangtonsAnt.Round64

open LangtonsAnt
open LangtonsAnt.Round62
open LangtonsAnt.Round63

/-! ## 0. Real-trajectory geometry -/

/-- A right/left turn always swaps the axis. -/
theorem turn_horizontal_ne (c : Bool) (d : Direction) :
    (turn c d).horizontal ≠ d.horizontal := by
  cases d <;> cases c <;>
    simp [turn, Direction.left, Direction.right, Direction.horizontal]

/-- The direction of the step taken at time `n`. -/
def moveDir (s : State) (n : Nat) : Direction :=
  turn ((run s n).board (run s n).pos) (run s n).dir

theorem pos_succ_moveDir (s : State) (n : Nat) :
    (run s (n + 1)).pos = move (run s n).pos (moveDir s n) := rfl

theorem dir_succ_moveDir (s : State) (n : Nat) :
    (run s (n + 1)).dir = moveDir s n := rfl

/-- Two grid steps in opposite directions have the same axis. -/
theorem move_opposite_horizontal {a b : Point} {d e : Direction}
    (h1 : move a d = b) (h2 : move b e = a) :
    d.horizontal = e.horizontal := by
  obtain ⟨x, y⟩ := a
  cases h1
  cases d <;> cases e <;> simp [move, Direction.horizontal] at h2 ⊢ <;> omega

/-- A real trajectory can never traverse both directions of the same edge. -/
theorem no_reverse_arc (s : State) {t1 : Nat} {u v : Point}
    (h : arcAt s t1 = (u, v)) :
    ¬ ∃ t, arcAt s t = (v, u) := by
  intro ⟨t, ht⟩
  have hp_t : (run s t).pos = v := congrArg Prod.fst ht
  have hp_s : (run s (t + 1)).pos = u := congrArg Prod.snd ht
  have hp1 : (run s t1).pos = u := congrArg Prod.fst h
  have hp2 : (run s (t1 + 1)).pos = v := congrArg Prod.snd h
  have hmove_t : move (run s t).pos (moveDir s t) = (run s (t + 1)).pos :=
    pos_succ_moveDir s t
  have hmove_1 : move (run s t1).pos (moveDir s t1) = (run s (t1 + 1)).pos :=
    pos_succ_moveDir s t1
  have hopp : (moveDir s t).horizontal = (moveDir s t1).horizontal := by
    apply move_opposite_horizontal (a := (run s t).pos) (b := (run s (t + 1)).pos)
    · simpa [hp_s, hp_t] using hmove_t
    · simpa only [hp1, hp2, hp_s, hp_t] using hmove_1
  have hsame : (run s (t + 1)).dir.horizontal = (run s t1).dir.horizontal := by
    apply same_cell_same_axis s
    rw [hp_s, hp1]
  have hmt : (moveDir s t).horizontal = (run s t1).dir.horizontal := by
    rw [← dir_succ_moveDir s t]
    exact hsame
  have hturn : (moveDir s t1).horizontal ≠ (run s t1).dir.horizontal := by
    exact turn_horizontal_ne ((run s t1).board (run s t1).pos) ((run s t1).dir)
  exact hturn (hopp.symm.trans hmt)

/-- A real trajectory never immediately backtracks: `p(n+2) ≠ p(n)`. -/
theorem pos_ne_two_ahead (s : State) (n : Nat) :
    (run s (n + 2)).pos ≠ (run s n).pos := by
  intro heq
  have h1 : move (run s n).pos (moveDir s n) = (run s (n + 1)).pos :=
    pos_succ_moveDir s n
  have h2 : move (run s (n + 1)).pos (moveDir s (n + 1)) = (run s (n + 2)).pos :=
    pos_succ_moveDir s (n + 1)
  have hne : (moveDir s (n + 1)).horizontal ≠ (moveDir s n).horizontal := by
    have ht := turn_horizontal_ne ((run s (n + 1)).board (run s (n + 1)).pos)
      ((run s (n + 1)).dir)
    rw [dir_succ_moveDir s n] at ht
    exact ht
  have hopp : (moveDir s (n + 1)).horizontal = (moveDir s n).horizontal := by
    apply move_opposite_horizontal (a := (run s (n + 1)).pos)
      (b := (run s (n + 2)).pos)
    · exact h2
    · simpa only [heq] using h1
  exact hne hopp



/-! ## 1. Generic walks and minimal simple paths -/

/-- The edges of `f` on `[0, L]` lie in `G`. -/
def IsWalk {V : Type} (G : V → V → Prop) (f : Nat → V) (L : Nat) : Prop :=
  ∀ i, i < L → G (f i) (f (i + 1))

/-- `f` is injective on `[0, L]` (a simple path). -/
def SimpleOn {V : Type} (f : Nat → V) (L : Nat) : Prop :=
  ∀ i j, i ≤ L → j ≤ L → f i = f j → i = j

/-- `f` avoids the vertex `u` at all internal indices of `[0, L]`. -/
def Avoids {V : Type} (f : Nat → V) (u : V) (L : Nat) : Prop :=
  ∀ i, 0 < i → i < L → f i ≠ u

/-- An undirected walk from `a` to `b` of length `L`, avoiding `u` internally. -/
def UPath {V : Type} (G : V → V → Prop) (u a b : V) (L : Nat)
    (f : Nat → V) : Prop :=
  f 0 = a ∧ f L = b ∧ IsWalk G f L ∧ Avoids f u L

/-- Shortening a walk by deleting a closed subwalk is again a `UPath`. -/
theorem upath_shortcut {V : Type} {G : V → V → Prop} {u a b : V} {L : Nat} {f : Nat → V}
    (hpath : UPath G u a b L f) {i j : Nat} (hij : i < j) (hjL : j ≤ L)
    (heq : f i = f j) :
    UPath G u a b (L - (j - i))
      (fun k => if k ≤ i then f k else f (j + (k - i))) := by
  obtain ⟨h0, hL, hwalk, hav⟩ := hpath
  let g : Nat → V := fun k => if k ≤ i then f k else f (j + (k - i))
  change UPath G u a b (L - (j - i)) g
  have hL'le : L - (j - i) ≤ L := by omega
  constructor
  · dsimp only [g]
    rw [ite_eq_left (by omega), h0]
  constructor
  · dsimp only [g]
    by_cases hle : L - (j - i) ≤ i
    · have hidx : L - (j - i) = i := by omega
      have hLj : L = j := by omega
      rw [ite_eq_left hle, hidx]
      calc f i = f j := heq
        _ = f L := by rw [hLj]
        _ = b := hL
    · have hidx : j + ((L - (j - i)) - i) = L := by omega
      rw [ite_eq_right hle, hidx, hL]
  constructor
  · intro k hk
    dsimp only [g]
    by_cases hki : k ≤ i
    · by_cases hklt : k < i
      · have hk1 : k + 1 ≤ i := by omega
        have hkL : k < L := by omega
        rw [ite_eq_left hki, ite_eq_left hk1]
        exact hwalk k hkL
      · have hkeq : k = i := by omega
        subst k
        have hjL' : j < L := by omega
        rw [ite_eq_left (Nat.le_refl i)]
        have hnot : ¬ (i + 1 ≤ i) := by omega
        rw [ite_eq_right hnot]
        have hidx : j + (i + 1 - i) = j + 1 := by omega
        rw [hidx, heq]
        exact hwalk j hjL'
    · have hnot : ¬ (k + 1 ≤ i) := by omega
      have hidx : j + ((k + 1) - i) = j + (k - i) + 1 := by omega
      have hkL : j + (k - i) < L := by omega
      rw [ite_eq_right hki, ite_eq_right hnot, hidx]
      exact hwalk (j + (k - i)) hkL
  · intro m hm0 hmL'
    dsimp only [g]
    by_cases hmi : m ≤ i
    · rw [ite_eq_left hmi]
      exact hav m hm0 (by omega)
    · rw [ite_eq_right hmi]
      exact hav (j + (m - i)) (by omega) (by omega)

/-- Among all `u`-avoiding walks from `a` to `b`, a shortest one exists. -/
theorem exists_minimal_upath {V : Type} (G : V → V → Prop) (u a b : V)
    (hex : ∃ L f, UPath G u a b L f) :
    ∃ L f, UPath G u a b L f ∧ ∀ L' f', UPath G u a b L' f' → L ≤ L' := by
  let P : Nat → Prop := fun L => ∃ f, UPath G u a b L f
  have key : ∀ n, P n → ∃ L, P L ∧ ∀ L', L' < L → ¬ P L' := by
    intro n hPn
    revert hPn
    apply Nat.strongRecOn
      (motive := fun k => P k → ∃ L, P L ∧ ∀ L', L' < L → ¬ P L') n
    intro n ih hPn
    by_cases hsmall : ∃ m, m < n ∧ P m
    · obtain ⟨m, hmn, hPm⟩ := hsmall
      exact ih m hmn hPm
    · exact ⟨n, hPn, fun m hmn hPm => hsmall ⟨m, hmn, hPm⟩⟩
  obtain ⟨L0, f0, h0⟩ := hex
  obtain ⟨L, hL, hmin⟩ := key L0 ⟨f0, h0⟩
  obtain ⟨f, hf⟩ := hL
  refine ⟨L, f, hf, ?_⟩
  intro L' f' h'
  by_cases hlt : L' < L
  · exact False.elim (hmin L' hlt ⟨f', h'⟩)
  · omega

/-- A shortest `u`-avoiding walk is a simple path. -/
theorem minimal_upath_simple {V : Type} {G : V → V → Prop} {u a b : V} {L : Nat}
    {f : Nat → V} (hpath : UPath G u a b L f)
    (hmin : ∀ L' f', UPath G u a b L' f' → L ≤ L') :
    SimpleOn f L := by
  intro i j hi hj heq
  by_cases hij : i = j
  · exact hij
  · exfalso
    by_cases hlt : i < j
    · have hshort := upath_shortcut hpath hlt hj heq
      have hle := hmin (L - (j - i))
        (fun k => if k ≤ i then f k else f (j + (k - i))) hshort
      omega
    · have hji : j < i := by omega
      have hshort := upath_shortcut hpath hji hi heq.symm
      have hle := hmin (L - (i - j))
        (fun k => if k ≤ j then f k else f (i + (k - j))) hshort
      omega

/-! ## 2. Graph-level cycle constructions -/

theorem SimpleOn.ne {V : Type} {f : Nat → V} {L : Nat} (h : SimpleOn f L)
    {i j : Nat} (hi : i ≤ L) (hj : j ≤ L) (hij : i ≠ j) : f i ≠ f j := by
  intro heq
  exact hij (h i j hi hj heq)

/-- A non-backtracking walk `R : a -> b`, together with the two spokes
`u-a`, `u-b`, closes into a non-backtracking closed walk of length `L+2`
which never uses the directed arc `(u,v)`. -/
theorem nb_walk_u_cycle {V : Type} {G : V → V → Prop} {u v a b : V}
    {L : Nat} {R : Nat → V}
    (hsym : ∀ x y, G x y → G y x)
    (hR0 : R 0 = a) (hRL : R L = b)
    (hwalk : IsWalk G R L)
    (hnbR : ∀ i, i + 2 ≤ L → R i ≠ R (i + 2))
    (hav : Avoids R u L)
    (ha_ne_u : a ≠ u) (hb_ne_u : b ≠ u) (hab : a ≠ b)
    (ha_ne_v : a ≠ v)
    (hua : G u a) (hub : G u b) :
    ∃ W : Nat → V, 0 < L + 2 ∧ W 0 = W (L + 2) ∧ IsWalk G W (L + 2) ∧
      (∀ i, i + 2 ≤ L + 2 → W i ≠ W (i + 2)) ∧
      (∀ i, i < L + 2 → ¬ (W i = u ∧ W (i + 1) = v)) := by
  let W : Nat → V :=
    fun k => if k ≤ L then R k else if k = L + 1 then u else a
  refine ⟨W, by omega, ?_, ?_, ?_, ?_⟩
  · dsimp only [W]
    rw [ite_eq_left (by omega), hR0]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · intro k hk
    dsimp only [W]
    by_cases hkL : k < L
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      exact hwalk k hkL
    · by_cases hkEq : k = L
      · subst k
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), hRL]
        exact hsym u b hub
      · have hk1 : k = L + 1 := by omega
        subst k
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [show (L + 1 + 1) = L + 2 by omega]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hua
  · intro i hi
    dsimp only [W]
    by_cases h2 : i + 2 ≤ L
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      exact hnbR i (by omega)
    · by_cases h2' : i + 2 = L + 1
      · have hiL : i = L - 1 := by omega
        subst i
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        by_cases hL1 : L = 1
        · subst L
          rw [hR0]
          exact ha_ne_u
        · exact hav (L - 1) (by omega) (by omega)
      · have hiL : i = L := by omega
        subst i
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hRL]
        exact fun h => hab h.symm
  · intro i hi hbad
    by_cases hiL : i < L
    · have hWi : W i = R i := by
        dsimp only [W]
        rw [ite_eq_left (by omega)]
      have hWi1 : W (i + 1) = R (i + 1) := by
        dsimp only [W]
        rw [ite_eq_left (by omega)]
      rw [hWi, hWi1] at hbad
      have hRu : R i ≠ u := by
        by_cases hi0 : i = 0
        · subst i
          simpa [hR0] using ha_ne_u
        · exact hav i (by omega) hiL
      exact hRu hbad.1
    · by_cases hiEq : i = L
      · subst i
        have hWi : W L = b := by
          dsimp only [W]
          rw [ite_eq_left (by omega), hRL]
        have hWi1 : W (L + 1) = u := by
          dsimp only [W]
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [hWi, hWi1] at hbad
        exact hb_ne_u hbad.1
      · have hi1 : i = L + 1 := by omega
        subst i
        have hWi : W (L + 1) = u := by
          dsimp only [W]
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        have hWi1 : W (L + 2) = a := by
          dsimp only [W]
          rw [show L + 1 + 1 = L + 2 by omega]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [hWi, hWi1] at hbad
        exact ha_ne_v hbad.2

theorem SimpleOn.nb {V : Type} {f : Nat → V} {L : Nat} (h : SimpleOn f L) :
    ∀ i, i + 2 ≤ L → f i ≠ f (i + 2) := by
  intro i hi heq
  have hii := h i (i + 2) (by omega) hi heq
  omega

theorem suffix_walk {V : Type} {G : V → V → Prop} {f : Nat → V} {L j : Nat}
    (h : IsWalk G f L) (hj : j ≤ L) :
    IsWalk G (fun k => f (j + k)) (L - j) := by
  intro k hk
  change G (f (j + k)) (f (j + (k + 1)))
  have hidx : j + (k + 1) = j + k + 1 := by omega
  rw [hidx]
  exact h (j + k) (by omega)

theorem suffix_simple {V : Type} {f : Nat → V} {L j : Nat}
    (h : SimpleOn f L) (hj : j ≤ L) :
    SimpleOn (fun k => f (j + k)) (L - j) := by
  intro i k hi hk heq
  have hik := h (j + i) (j + k) (by omega) (by omega) heq
  omega

theorem suffix_avoids {V : Type} {f : Nat → V} {u : V} {L j : Nat}
    (h : Avoids f u L) (hj : j ≤ L) (hj0 : 0 < j) :
    Avoids (fun k => f (j + k)) u (L - j) := by
  intro k hk0 hkL
  exact h (j + k) (by omega) (by omega)

/-- A suffix of a simple path, starting at a point `w` on the path and ending
at `z`, plus the spur `w-u-z`, gives a non-backtracking closed walk avoiding
the directed arc `(u,v)`. -/
theorem occurs_suffix_cycle {V : Type} {G : V → V → Prop} {u v z w : V}
    {L j : Nat} {Q : Nat → V}
    (hsym : ∀ a b, G a b → G b a)
    (hQL : Q L = z) (hwalk : IsWalk G Q L) (hsimple : SimpleOn Q L)
    (hav : Avoids Q u L)
    (hjL : j ≤ L) (hj0 : 0 < j) (hQj : Q j = w)
    (hwu : w ≠ u) (hzu : z ≠ u) (hwz : w ≠ z) (hwv : w ≠ v)
    (huw : G u w) (huz : G u z) :
    ∃ L' W, 0 < L' ∧ W 0 = W L' ∧ IsWalk G W L' ∧
      (∀ i, i + 2 ≤ L' → W i ≠ W (i + 2)) ∧
      (∀ i, i < L' → ¬ (W i = u ∧ W (i + 1) = v)) := by
  let R : Nat → V := fun k => Q (j + k)
  have hR0 : R 0 = w := by dsimp only [R]; simpa using hQj
  have hRL : R (L - j) = z := by
    dsimp only [R]
    rw [show j + (L - j) = L by omega, hQL]
  have hRwalk : IsWalk G R (L - j) := suffix_walk hwalk hjL
  have hRnb : ∀ i, i + 2 ≤ L - j → R i ≠ R (i + 2) :=
    SimpleOn.nb (suffix_simple hsimple hjL)
  have hRav : Avoids R u (L - j) := suffix_avoids hav hjL hj0
  obtain ⟨W, hpos, hW⟩ := nb_walk_u_cycle hsym hR0 hRL hRwalk hRnb hRav hwu hzu hwz hwv huw huz
  exact ⟨L - j + 2, W, by omega, hW⟩

/-- Least witness for a decidable (indeed any) predicate on `Nat`. -/
theorem exists_least_of_exists {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
  obtain ⟨n, hn⟩ := h
  revert hn
  apply Nat.strongRecOn
    (motive := fun n => P n → ∃ k, P k ∧ ∀ m, m < k → ¬ P m) n
  intro n ih hn
  by_cases hsmall : ∃ m, m < n ∧ P m
  · obtain ⟨m, hmn, hPm⟩ := hsmall
    exact ih m hmn hPm
  · exact ⟨n, hn, fun m hmn hPm => hsmall ⟨m, hmn, hPm⟩⟩

/-- Two simple paths `P1 : v -> x`, `P2 : v -> y` (both avoiding `u`) whose
endpoints differ give a non-backtracking closed walk avoiding the directed arc
`(u,v)`, provided the two last steps `x -> u`, `y -> u` exist. -/
theorem two_suffix_paths_cycle {V : Type} {G : V → V → Prop} {u v x y : V}
    {L1 L2 e d : Nat} {P1 P2 : Nat → V}
    (hsym : ∀ a b, G a b → G b a)
    (hP10 : P1 0 = v)
    (hP1L : P1 L1 = x) (hP2L : P2 L2 = y)
    (hW1 : IsWalk G P1 L1) (hW2 : IsWalk G P2 L2)
    (hS1 : SimpleOn P1 L1) (hS2 : SimpleOn P2 L2)
    (hA1 : Avoids P1 u L1) (hA2 : Avoids P2 u L2)
    (he : e = d + 1) (heL1 : e ≤ L1) (heL2 : e ≤ L2)
    (hcommon : P1 d = P2 d) (hdiff : P1 e ≠ P2 e)
    (hxu : x ≠ u) (hyu : y ≠ u) (hxy : x ≠ y) (hxv : x ≠ v)
    (hvu : v ≠ u)
    (hux : G u x) (huy : G u y) :
    ∃ L W, 0 < L ∧ W 0 = W L ∧ IsWalk G W L ∧
      (∀ i, i + 2 ≤ L → W i ≠ W (i + 2)) ∧
      (∀ i, i < L → ¬ (W i = u ∧ W (i + 1) = v)) := by
  let A := L1 - d
  let B := L2 - d
  let R : Nat → V :=
    fun k => if k ≤ A then P1 (L1 - k) else P2 (d + (k - A))
  have hA1' : 1 ≤ A := by dsimp only [A]; omega
  have hB1' : 1 ≤ B := by dsimp only [B]; omega
  have hR0 : R 0 = x := by
    have h0 : 0 ≤ A := by omega
    have hR : R 0 = P1 (L1 - 0) := by
      dsimp only [R]
      simp only [ite_eq_left h0]
    rw [hR, show L1 - 0 = L1 by omega, hP1L]
  have hRL : R (A + B) = y := by
    have h0 : ¬ (A + B ≤ A) := by omega
    have hR : R (A + B) = P2 (d + (A + B - A)) := by
      dsimp only [R]
      simp only [ite_eq_right h0]
    rw [hR]
    rw [show d + (A + B - A) = L2 by dsimp only [A, B]; omega, hP2L]
  have hRwalk : IsWalk G R (A + B) := by
    intro k hk
    by_cases h1 : k + 1 ≤ A
    · have h0 : k ≤ A := by omega
      have hRk : R k = P1 (L1 - k) := by
        dsimp only [R]
        simp only [ite_eq_left h0]
      have hRk1 : R (k + 1) = P1 (L1 - (k + 1)) := by
        dsimp only [R]
        simp only [ite_eq_left h1]
      rw [hRk, hRk1]
      have hidx2 : L1 - (k + 1) + 1 = L1 - k := by omega
      have hstep := hW1 (L1 - (k + 1)) (by omega)
      rw [hidx2] at hstep
      exact hsym _ _ hstep
    · by_cases h2 : k = A
      · subst k
        have h0 : A ≤ A := by omega
        have h1 : ¬ (A + 1 ≤ A) := by omega
        have hRk : R A = P1 (L1 - A) := by
          dsimp only [R]
          simp only [ite_eq_left h0]
        have hRk1 : R (A + 1) = P2 (d + (A + 1 - A)) := by
          dsimp only [R]
          simp only [ite_eq_right h1]
        rw [hRk, hRk1]
        rw [show L1 - A = d by dsimp only [A]; omega,
          show d + (A + 1 - A) = d + 1 by omega, hcommon]
        exact hW2 d (by omega)
      · have hkA : A < k := by omega
        have h0 : ¬ (k ≤ A) := by omega
        have h1 : ¬ (k + 1 ≤ A) := by omega
        have hRk : R k = P2 (d + (k - A)) := by
          dsimp only [R]
          simp only [ite_eq_right h0]
        have hRk1 : R (k + 1) = P2 (d + (k + 1 - A)) := by
          dsimp only [R]
          simp only [ite_eq_right h1]
        rw [hRk, hRk1]
        rw [show d + (k + 1 - A) = d + (k - A) + 1 by omega]
        exact hW2 (d + (k - A)) (by omega)
  have hRnb : ∀ i, i + 2 ≤ A + B → R i ≠ R (i + 2) := by
    intro i hi
    by_cases h1 : i + 2 ≤ A
    · have h0 : i ≤ A := by omega
      have hRi : R i = P1 (L1 - i) := by
        dsimp only [R]
        simp only [ite_eq_left h0]
      have hRi2 : R (i + 2) = P1 (L1 - (i + 2)) := by
        dsimp only [R]
        simp only [ite_eq_left h1]
      rw [hRi, hRi2]
      have hne : L1 - i ≠ L1 - (i + 2) := by omega
      exact hS1.ne (by omega) (by omega) hne
    · by_cases h2 : i + 2 = A + 1
      · have hiA : i = A - 1 := by omega
        subst i
        have h0 : A - 1 ≤ A := by omega
        have h1 : ¬ (A - 1 + 2 ≤ A) := by omega
        have hRi : R (A - 1) = P1 (L1 - (A - 1)) := by
          dsimp only [R]
          simp only [ite_eq_left h0]
        have hRi2 : R (A - 1 + 2) = P2 (d + (A - 1 + 2 - A)) := by
          dsimp only [R]
          simp only [ite_eq_right h1]
        rw [hRi, hRi2]
        rw [show L1 - (A - 1) = d + 1 by dsimp only [A]; omega,
          show d + (A - 1 + 2 - A) = d + 1 by omega]
        simpa [he] using hdiff
      · by_cases hiA : i = A
        · subst i
          have h0 : A ≤ A := by omega
          have h1 : ¬ (A + 2 ≤ A) := by omega
          have hRi : R A = P1 (L1 - A) := by
            dsimp only [R]
            simp only [ite_eq_left h0]
          have hRi2 : R (A + 2) = P2 (d + (A + 2 - A)) := by
            dsimp only [R]
            simp only [ite_eq_right h1]
          rw [hRi, hRi2]
          rw [show L1 - A = d by dsimp only [A]; omega,
            show d + (A + 2 - A) = d + 2 by omega, hcommon]
          exact hS2.ne (by omega) (by omega) (by omega)
        · have hiA' : A < i := by omega
          have h0 : ¬ (i ≤ A) := by omega
          have h1 : ¬ (i + 2 ≤ A) := by omega
          have hRi : R i = P2 (d + (i - A)) := by
            dsimp only [R]
            simp only [ite_eq_right h0]
          have hRi2 : R (i + 2) = P2 (d + (i + 2 - A)) := by
            dsimp only [R]
            simp only [ite_eq_right h1]
          rw [hRi, hRi2]
          rw [show d + (i + 2 - A) = d + (i - A) + 2 by omega]
          exact hS2.ne (by omega) (by omega) (by omega)
  have hRav : Avoids R u (A + B) := by
    intro k hk0 hkL
    by_cases h1 : k ≤ A
    · have hRk : R k = P1 (L1 - k) := by
        dsimp only [R]
        simp only [ite_eq_left h1]
      rw [hRk]
      by_cases hk0' : k = 0
      · subst k
        rw [show L1 - 0 = L1 by omega, hP1L]
        exact hxu
      · by_cases hkL1 : k = L1
        · subst k
          rw [show L1 - L1 = 0 by omega, hP10]
          exact hvu
        · have hkle : k ≤ L1 := by dsimp only [A] at h1; omega
          have hklt : k < L1 := by omega
          have hpos : 0 < L1 - k := by omega
          have hlt : L1 - k < L1 := by omega
          exact hA1 (L1 - k) hpos hlt
    · have hRk : R k = P2 (d + (k - A)) := by
        dsimp only [R]
        simp only [ite_eq_right h1]
      rw [hRk]
      exact hA2 (d + (k - A)) (by omega) (by omega)
  obtain ⟨W, hpos, hW⟩ := nb_walk_u_cycle hsym hR0 hRL hRwalk hRnb hRav hxu hyu hxy hxv hux huy
  exact ⟨A + B + 2, W, by omega, hW⟩

/-- The complete graph lemma behind `(R1a')`: two simple `u`-avoiding paths
from `v` to `x` and `v` to `y`, with `x ≠ y`, produce an `(u,v)`-free
non-backtracking closed walk.  Prefix cases are handled separately from the
first-difference case. -/
theorem two_paths_give_cycle {V : Type} {G : V → V → Prop} {u v x y : V}
    {L1 L2 : Nat} {P1 P2 : Nat → V}
    (hsym : ∀ a b, G a b → G b a)
    (hP10 : P1 0 = v) (hP20 : P2 0 = v)
    (hP1L : P1 L1 = x) (hP2L : P2 L2 = y)
    (hW1 : IsWalk G P1 L1) (hW2 : IsWalk G P2 L2)
    (hS1 : SimpleOn P1 L1) (hS2 : SimpleOn P2 L2)
    (hA1 : Avoids P1 u L1) (hA2 : Avoids P2 u L2)
    (hxu : x ≠ u) (hyu : y ≠ u) (hxy : x ≠ y) (hxv : x ≠ v)
    (hyv : y ≠ v) (hvu : v ≠ u)
    (hux : G u x) (huy : G u y) :
    ∃ L W, 0 < L ∧ W 0 = W L ∧ IsWalk G W L ∧
      (∀ i, i + 2 ≤ L → W i ≠ W (i + 2)) ∧
      (∀ i, i < L → ¬ (W i = u ∧ W (i + 1) = v)) := by
  classical
  by_cases hxP2 : ∃ j, j ≤ L2 ∧ P2 j = x
  · obtain ⟨j, hjL, hjx⟩ := hxP2
    have hj0 : 0 < j := by
      by_cases hj : j = 0
      · subst j
        exact False.elim (hxv (hjx.symm.trans hP20))
      · omega
    have hjlt : j < L2 := by
      by_cases hje : j = L2
      · subst j
        have hxy' : x = y := by rw [← hjx, hP2L]
        exact False.elim (hxy hxy')
      · omega
    exact occurs_suffix_cycle hsym hP2L hW2 hS2 hA2 (by omega : j ≤ L2) hj0 hjx
      hxu hyu hxy hxv hux huy
  · by_cases hyP1 : ∃ j, j ≤ L1 ∧ P1 j = y
    · obtain ⟨j, hjL, hjy⟩ := hyP1
      have hj0 : 0 < j := by
        by_cases hj : j = 0
        · subst j
          exact False.elim (hyv (hjy.symm.trans hP10))
        · omega
      have hjlt : j < L1 := by
        by_cases hje : j = L1
        · subst j
          have hyx : y = x := by rw [← hjy, hP1L]
          exact False.elim (hxy hyx.symm)
        · omega
      exact occurs_suffix_cycle hsym hP1L hW1 hS1 hA1 (by omega : j ≤ L1) hj0 hjy
        hyu hxu hxy.symm hyv huy hux
    · have hexdiff : ∃ e, e ≤ min L1 L2 ∧ P1 e ≠ P2 e := by
        by_cases h : ∃ e, e ≤ min L1 L2 ∧ P1 e ≠ P2 e
        · exact h
        · exfalso
          have halleq : ∀ e, e ≤ min L1 L2 → P1 e = P2 e := by
            intro e he
            by_cases hne : P1 e ≠ P2 e
            · exact False.elim (h ⟨e, he, hne⟩)
            · by_cases heq : P1 e = P2 e
              · exact heq
              · exact False.elim (hne heq)
          by_cases hL : L1 ≤ L2
          · have hmin : min L1 L2 = L1 := by omega
            have hxP2' : P2 L1 = x := by rw [← hP1L, halleq L1 (by omega)]
            have hL1lt : L1 < L2 := by
              by_cases heq : L1 = L2
              · have hxy' : x = y := by
                  rw [← hxP2', ← hP2L, heq]
                exact False.elim (hxy hxy')
              · omega
            exact hxP2 ⟨L1, by omega, hxP2'⟩
          · have hmin : min L1 L2 = L2 := by omega
            have hyP1' : P1 L2 = y := by rw [← hP2L, halleq L2 (by omega)]
            have hL2lt : L2 < L1 := by
              by_cases heq : L1 = L2
              · have hyx : y = x := by
                  rw [← hyP1', ← hP1L, heq]
                exact False.elim (hxy hyx.symm)
              · omega
            exact hyP1 ⟨L2, by omega, hyP1'⟩
      obtain ⟨e, he_spec, he_min⟩ := exists_least_of_exists hexdiff
      have he1 : 1 ≤ e := by
        by_cases he0 : e = 0
        · exfalso
          exact he_spec.2 (by rw [he0, hP10, hP20])
        · omega
      let d := e - 1
      have hd_lt : d < e := by dsimp only [d]; omega
      have hd_le : d ≤ min L1 L2 := by omega
      have hcommon : P1 d = P2 d := by
        by_cases hne : P1 d ≠ P2 d
        · exact False.elim (he_min d hd_lt ⟨hd_le, hne⟩)
        · by_cases heq : P1 d = P2 d
          · exact heq
          · exact False.elim (hne heq)
      have heL1 : e ≤ L1 := by omega
      have heL2 : e ≤ L2 := by omega
      exact two_suffix_paths_cycle hsym hP10 hP1L hP2L hW1 hW2 hS1 hS2 hA1 hA2
        (by show e = (e - 1) + 1; omega) heL1 heL2 hcommon he_spec.2
        hxu hyu hxy hxv hvu hux huy

/-! ## 3. Instantiation to real trajectories -/

/-- The graph-theoretic content of `r = 1`: every simple cycle window in the
used graph uses the directed arc `alpha`. -/
def CycleThroughAlpha (s : State) (α : Point × Point) : Prop :=
  ∀ (p : Nat → Point) (a L : Nat),
    IsSimpleCycleWindow (usedEdge s) p a L →
      ∃ i, i < L ∧ p (a + i) = α.1 ∧ p (a + i + 1) = α.2

/-- A trajectory segment avoiding `u` is a `UPath`. -/
theorem trajectory_upath (s : State) {a b : Nat} {u : Point} (hab : a ≤ b)
    (hno : ∀ j, a < j → j < b → (run s j).pos ≠ u) :
    UPath (usedEdge s) u ((run s a).pos) ((run s b).pos) (b - a)
      (fun k => (run s (a + k)).pos) := by
  have hab' : a + (b - a) = b := by omega
  constructor
  · simp
  constructor
  · simp [hab']
  constructor
  · intro k hk
    change usedEdge s (run s (a + k)).pos (run s (a + (k + 1))).pos
    have hidx : a + (k + 1) = a + k + 1 := by omega
    rw [hidx]
    exact trajectory_usedEdge s (a + k)
  · intro k hk0 hkL
    exact hno (a + k) (by omega) (by omega)

/-- `(R1b')`: between two consecutive traversals of `alpha`, the source cell of
`alpha` is not revisited. -/
theorem no_revisit_between_consecutive_alpha (s : State) (α : Point × Point)
    (hUnique : CycleThroughAlpha s α) {n m : Nat} (_hnm : n < m)
    (harcn : arcAt s n = α) (harcm : arcAt s m = α)
    (hno : ∀ j, n < j → j < m → arcAt s j ≠ α) :
    ∀ j, n < j → j < m → (run s j).pos ≠ (run s n).pos := by
  rcases α with ⟨u, v⟩
  have hun : (run s n).pos = u := congrArg Prod.fst harcn
  have hum : (run s m).pos = u := congrArg Prod.fst harcm
  intro j hnj hjm hpos
  have hclosed : ∃ a L, j ≤ a ∧ a + L ≤ m ∧
      ClosedWindow (fun n => (run s n).pos) a L := by
    refine ⟨j, m - j, by omega, by omega, by omega, ?_⟩
    change (run s (j + (m - j))).pos = (run s j).pos
    rw [show j + (m - j) = m by omega, hum, hpos, hun]
  have hnb : ∀ a L, j ≤ a → a + L ≤ m →
      ClosedWindow (fun n => (run s n).pos) a L →
      ∀ i, i + 2 ≤ L → (run s (a + i)).pos ≠ (run s (a + i + 2)).pos := by
    intro a L _ _ _ i hi
    exact Ne.symm (pos_ne_two_ahead s (a + i))
  have havoid : ∀ t, j ≤ t → t < m →
      ¬ ((run s t).pos = u ∧ (run s (t + 1)).pos = v) := by
    intro t htj htm hpair
    have harc : arcAt s t = (u, v) := by
      dsimp [arcAt]
      exact Prod.ext hpair.1 hpair.2
    exact hno t (by omega) htm harc
  exact no_alpha_free_nonbacktracking (usedEdge s) (fun n => (run s n).pos)
    j m u v
    (fun n _ _ => trajectory_usedEdge s n)
    (usedEdge_irrefl s)
    (fun a L _ _ hcyc => hUnique (fun n => (run s n).pos) a L hcyc)
    hclosed hnb havoid

/-- `(R1a')`: the last predecessors of two consecutive returns to `alpha` are
equal (otherwise the two `u`-avoiding returns close an `alpha`-free cycle). -/
theorem pred_eq_of_consecutive_alpha (s : State) (α : Point × Point)
    (hUnique : CycleThroughAlpha s α) {n m k : Nat}
    (hnm : n < m) (hmk : m < k)
    (harcn : arcAt s n = α) (harcm : arcAt s m = α) (harck : arcAt s k = α)
    (hno1 : ∀ j, n < j → j < m → arcAt s j ≠ α)
    (hno2 : ∀ j, m < j → j < k → arcAt s j ≠ α) :
    (run s (m - 1)).pos = (run s (k - 1)).pos := by
  rcases α with ⟨u, v⟩
  have hun : (run s n).pos = u := congrArg Prod.fst harcn
  have hvn : (run s (n + 1)).pos = v := congrArg Prod.snd harcn
  have hum : (run s m).pos = u := congrArg Prod.fst harcm
  have hvm : (run s (m + 1)).pos = v := congrArg Prod.snd harcm
  have huk : (run s k).pos = u := congrArg Prod.fst harck
  have hvu : v ≠ u := by
    intro h
    have hstep := trajectory_usedEdge s n
    rw [hun, hvn, h] at hstep
    exact usedEdge_irrefl s u hstep
  by_cases hEq : (run s (m - 1)).pos = (run s (k - 1)).pos
  · exact hEq
  · exfalso
    have hxy : (run s (m - 1)).pos ≠ (run s (k - 1)).pos := hEq
    have hrev1 := no_revisit_between_consecutive_alpha s (u, v) hUnique
      hnm harcn harcm hno1
    have hrev2 := no_revisit_between_consecutive_alpha s (u, v) hUnique
      hmk harcm harck hno2
    have hk2 : m + 2 ≤ k := by
      by_cases h : k = m + 1
      · exfalso
        have hvu' : v = u := by
          rw [← hvm, ← h]
          exact huk
        exact hvu hvu'
      · omega
    have hm2 : n + 2 ≤ m := by
      by_cases h : m = n + 1
      · exfalso
        have hvu' : v = u := by
          rw [← hvn, ← h]
          exact hum
        exact hvu hvu'
      · omega
    have hno2u : ∀ j, m + 1 < j → j < k - 1 → (run s j).pos ≠ u := by
      intro j hj1 hjk
      have hne := hrev2 j (by omega) (by omega)
      simpa [hum] using hne
    have hno1u : ∀ j, n + 1 < j → j < m - 1 → (run s j).pos ≠ u := by
      intro j hj1 hjm
      have hne := hrev1 j (by omega) (by omega)
      simpa [hun] using hne
    have hpath2 : UPath (usedEdge s) u ((run s (m + 1)).pos) ((run s (k - 1)).pos)
        ((k - 1) - (m + 1)) (fun i => (run s (m + 1 + i)).pos) :=
      trajectory_upath s (a := m + 1) (b := k - 1) (by omega) hno2u
    have hpath1 : UPath (usedEdge s) u ((run s (n + 1)).pos) ((run s (m - 1)).pos)
        ((m - 1) - (n + 1)) (fun i => (run s (n + 1 + i)).pos) :=
      trajectory_upath s (a := n + 1) (b := m - 1) (by omega) hno1u
    obtain ⟨L2, P2, hP2path, hP2min⟩ :=
      exists_minimal_upath (usedEdge s) u ((run s (m + 1)).pos) ((run s (k - 1)).pos)
        ⟨_, _, hpath2⟩
    obtain ⟨L1, P1, hP1path, hP1min⟩ :=
      exists_minimal_upath (usedEdge s) u ((run s (n + 1)).pos) ((run s (m - 1)).pos)
        ⟨_, _, hpath1⟩
    have hP1simple : SimpleOn P1 L1 := minimal_upath_simple hP1path hP1min
    have hP2simple : SimpleOn P2 L2 := minimal_upath_simple hP2path hP2min
    obtain ⟨hP20s, hP2end, hP2walk, hP2av⟩ := hP2path
    obtain ⟨hP10s, hP1end, hP1walk, hP1av⟩ := hP1path
    have hP20 : P2 0 = v := hP20s.trans hvm
    have hP10 : P1 0 = v := hP10s.trans hvn
    have hxm : usedEdge s ((run s (m - 1)).pos) u := by
      have hstep := trajectory_usedEdge s (m - 1)
      have hm1 : m - 1 + 1 = m := by omega
      rw [hm1, hum] at hstep
      exact hstep
    have hyk : usedEdge s ((run s (k - 1)).pos) u := by
      have hstep := trajectory_usedEdge s (k - 1)
      have hk1 : k - 1 + 1 = k := by omega
      rw [hk1, huk] at hstep
      exact hstep
    have hux : usedEdge s u ((run s (m - 1)).pos) := usedEdge_symm s _ _ hxm
    have huy : usedEdge s u ((run s (k - 1)).pos) := usedEdge_symm s _ _ hyk
    have hxu : (run s (m - 1)).pos ≠ u := by
      intro h
      exact usedEdge_irrefl s u (by simpa [h] using hxm)
    have hyu : (run s (k - 1)).pos ≠ u := by
      intro h
      exact usedEdge_irrefl s u (by simpa [h] using hyk)
    have hxv : (run s (m - 1)).pos ≠ v := by
      intro h
      have hrev : arcAt s (m - 1) = (v, u) := by
        change ((run s (m - 1)).pos, (run s (m - 1 + 1)).pos) = (v, u)
        rw [show m - 1 + 1 = m by omega, h, hum]
      exact no_reverse_arc s harcn ⟨m - 1, hrev⟩
    have hyv : (run s (k - 1)).pos ≠ v := by
      intro h
      have hrev : arcAt s (k - 1) = (v, u) := by
        change ((run s (k - 1)).pos, (run s (k - 1 + 1)).pos) = (v, u)
        rw [show k - 1 + 1 = k by omega, h, huk]
      exact no_reverse_arc s harcn ⟨k - 1, hrev⟩
    obtain ⟨L, W, hLpos, hWclosed, hWwalk, hWnb, hWavoid⟩ :=
      two_paths_give_cycle (G := usedEdge s) (u := u) (v := v) (hsym := usedEdge_symm s)
        hP10 hP20 hP1end hP2end hP1walk hP2walk hP1simple hP2simple
        hP1av hP2av hxu hyu hxy hxv hyv hvu hux huy
    exact no_alpha_free_nonbacktracking (usedEdge s) W 0 L u v
      (fun i _ hi => hWwalk i hi)
      (usedEdge_irrefl s)
      (fun a L' _ _ hcyc => hUnique W a L' hcyc)
      ⟨0, L, by omega, by omega, hLpos, by simpa using hWclosed.symm⟩
      (fun a L' _ _ _ i hi => hWnb (a + i) (by omega))
      (fun t _ ht => hWavoid t ht)

/-- `(R1a')` and `(R1b')` together discharge Round 62's `ReturnStructure`. -/
theorem return_structure_of_cycle_through_alpha (s : State) (α : Point × Point)
    (hUnique : CycleThroughAlpha s α) (N : Nat) :
    ReturnStructure s N α := by
  intro n m k hnm hmk hkN hnα hmα hkα hno1 hno2
  have hpred := pred_eq_of_consecutive_alpha s α hUnique hnm hmk hnα hmα hkα hno1 hno2
  have hrev := no_revisit_between_consecutive_alpha s α hUnique hmk hmα hkα hno2
  constructor
  · have hposm : move (run s (m - 1)).pos (moveDir s (m - 1)) = (run s m).pos := by
      simpa [show m - 1 + 1 = m by omega] using (pos_succ_moveDir s (m - 1)).symm
    have hposk : move (run s (k - 1)).pos (moveDir s (k - 1)) = (run s k).pos := by
      simpa [show k - 1 + 1 = k by omega] using (pos_succ_moveDir s (k - 1)).symm
    have hdir_m : (run s m).dir = moveDir s (m - 1) := by
      have h := dir_succ_moveDir s (m - 1)
      rwa [show m - 1 + 1 = m by omega] at h
    have hdir_k : (run s k).dir = moveDir s (k - 1) := by
      have h := dir_succ_moveDir s (k - 1)
      rwa [show k - 1 + 1 = k by omega] at h
    have hmoveeq : move (run s (m - 1)).pos (moveDir s (m - 1)) =
        move (run s (m - 1)).pos (moveDir s (k - 1)) := by
      rw [hposm]
      rw [hpred]
      rw [hposk]
      have hum : (run s m).pos = α.1 := congrArg Prod.fst hmα
      have huk : (run s k).pos = α.1 := congrArg Prod.fst hkα
      rw [hum, huk]
    have hdm : moveDir s (m - 1) = moveDir s (k - 1) :=
      move_inj ((run s (m - 1)).pos) hmoveeq
    rw [hdir_m, hdir_k, hdm]
  · intro j hmj hjk
    exact hrev j hmj hjk

/-- **Unconditional `r = 1` kernel theorem**: if the used graph has a unique
simple cycle and that cycle uses `alpha`, then `alpha` is traversed at most
twice. -/
theorem mult_le_two_of_cycle_through_alpha (s : State) (N : Nat)
    (α : Point × Point) (hUnique : CycleThroughAlpha s α) :
    mult s N α ≤ 2 :=
  mult_le_two_of_return_structure s N α
    (return_structure_of_cycle_through_alpha s α hUnique N)


end LangtonsAnt.Round64
