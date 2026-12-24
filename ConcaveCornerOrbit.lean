import ConcaveCorner
/-
Every corner `Q^j C` and `V[0:22] Q^j C` between two infinite clean walls reproduces itself,
shifted by (2, 2), lap after lap.  Main result: `corner_laps`.
-/
set_option linter.deprecated false
set_option linter.unusedVariables false
namespace ConcaveCorner
open Langton

theorem foll_append (u v) : ∀ s, foll (u ++ v) s ↔ foll u s ∧ foll v (run u.length s) := by
  induction u with
  | nil => intro s; simp [foll, run]
  | cons b u ih => intro s; simp only [List.cons_append, foll, ih, List.length_cons, run, and_assoc]
theorem foll_get (w) : ∀ s n, foll w s → n < w.length →
    (run n s).black (run n s).x (run n s).y = w.getD n R := by
  induction w with
  | nil => intro s n _ h; simp at h
  | cons b w ih =>
    intro s n h hn
    cases n with
    | zero => simpa [run] using h.1
    | succ n => simpa [run] using ih (step s) n h.2 (by simpa using hn)
theorem untouched (w) : ∀ s n a c, foll w s → n ≤ w.length → vl (evS w s) a c = [] →
    (run n s).black a c = s.black a c := by
  induction w with
  | nil => intro s n a c _ hn _; have : n = 0 := by simpa using hn
           subst this; rfl
  | cons b w ih =>
    intro s n a c h hn hv
    cases n with
    | zero => rfl
    | succ n =>
      rw [evS_cons b w s h.1, vl_cons] at hv
      by_cases hz : s.x = a ∧ s.y = c
      · simp [hz] at hv
      · rw [if_neg hz] at hv
        rw [run, ih (step s) n a c h.2 (by simpa using hn) hv, step_black, if_neg hz]

/-! ## The walls -/
theorem fcore (b j) : Fwd (core b j) N0 E0 := (fpre b).app ((fQ.rep j).app fC)
def word (b : Bool) (j N M : Nat) : List Bool := rep V N ++ (core b j ++ rep V M)
def evF (b : Bool) (j N M : Nat) : List Ev := ev (word b j N M) (4 * N) 0 0 1
def evPast (n N : Nat) : List Ev := ev (rep V n) (4 * ((n + N : Nat) : Int)) 0 0 1
def K (f : Int) : Nat := f.natAbs + 10
/-- the wall before the lap -/
def A (b : Bool) (j : Nat) (a c : Int) : Bool := col (evF b j (K (c - a)) (K (c - a))) a c

theorem XV : X' V N0 = -4 := by decide +kernel
theorem YV : Y' V N0 = 0 := by decide +kernel
theorem XYrep : ∀ n : Nat, X' (rep V n) N0 = -4 * n ∧ Y' (rep V n) N0 = 0
  | 0 => by simp [rep, X', Y', fin]
  | n + 1 => by
    have h := fin_app V (rep V n) N0
    have := XYrep n
    rw [fV.hd, XV, YV] at h
    rw [rep]; refine ⟨?_, ?_⟩ <;> omega
theorem fin_rep (n N : Nat) : fin (rep V n) (4 * ((n + N : Nat) : Int)) 0 0 1 = (4 * (N : Int), 0, 0, 1) := by
  have h := fin_at (rep V n) (4 * ((n + N : Nat) : Int)) 0 N0
  have h1 := XYrep n
  rw [(fV.rep n).hd, h1.1, h1.2] at h
  have h2 : fin (rep V n) (4 * ((n + N : Nat) : Int)) 0 0 1 = _ := h
  rw [h2]; simp only [N0, Prod.mk.injEq, and_true]; omega
theorem past_off {n N : Nat} {f : Int} (h : -4 * (N : Int) + 2 < f) : Off (evPast n N) f := by
  intro e he
  have h0 := ev_at (rep V n) (4 * ((n + N : Nat) : Int)) 0 N0
  have h1 : evPast n N = _ := h0
  rw [h1] at he
  obtain ⟨e', h2, h3⟩ := mem_sh he
  have := (fV.rep n).hi e' h2
  rw [P_rep fV, pV] at this
  omega
theorem past_add (m n N : Nat) : evPast (m + n) N = evPast m (n + N) ++ evPast n N := by
  rw [evPast, rep_add, ev_append]
  have h := fin_rep m (n + N)
  rw [show m + n + N = m + (n + N) by omega, h]; rfl
theorem evF_past (b j) (n N M : Nat) : evF b j (n + N) M = evPast n N ++ evF b j N M := by
  rw [evF, word, rep_add, List.append_assoc, ev_append, fin_rep]; rfl
theorem word_fut (b j) (N M m : Nat) : word b j N (M + m) = word b j N M ++ rep V m := by
  simp [word, rep_add]
def evFut (b : Bool) (j N M m : Nat) : List Ev :=
  let q := fin (word b j N M) (4 * N) 0 0 1
  ev (rep V m) q.1 q.2.1 q.2.2.1 q.2.2.2
theorem evF_fut (b j) (N M m : Nat) : evF b j N (M + m) = evF b j N M ++ evFut b j N M m := by
  rw [evF, word_fut, ev_append]; rfl
theorem fword (b j N M) : Fwd (word b j N M) N0 E0 := (fV.rep N).app ((fcore b j).app (fV'.rep M))
theorem P_word (b j) (N M : Nat) : P (word b j N M) N0 = 4 * N + P (core b j) N0 + 4 * M := by
  rw [word, P_append, (fV.rep N).hd, P_append, (fcore b j).hd, P_rep fV, P_rep fV', pV, pV']; omega
theorem fut_off {b j} {N M m : Nat} {f : Int} (h : f < 4 * (M : Int) - 3) : Off (evFut b j N M m) f := by
  intro e he
  have hq := fin_at (word b j N M) (4 * (N : Int)) 0 N0
  have hq' : fin (word b j N M) (4 * (N : Int)) 0 0 1 = _ := hq
  rw [(fword b j N M).hd] at hq'
  rw [evFut, hq'] at he
  have h0 := ev_at (rep V m) (X' (word b j N M) N0 + 4 * N) (Y' (word b j N M) N0 + 0) E0
  dsimp only at he
  rw [h0] at he
  obtain ⟨e', h2, h3⟩ := mem_sh he
  have h4 := (fV'.rep m).lo e' h2
  have h5 := P_word b j N M
  have h6 := (fcore b j).pos
  have h7 : P (word b j N M) N0 = Y' (word b j N M) N0 - X' (word b j N M) N0 := rfl
  omega

theorem stab (b j) {a c : Int} {N M : Nat} (hN : K (c - a) ≤ N) (hM : K (c - a) ≤ M) :
    col (evF b j N M) a c = A b j a c := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hM
  rw [evF_past, evF_fut, col_append, col_append, col_off (past_off (by simp only [K]; omega)),
    col_off (fut_off (by simp only [K]; omega))]
  simp [A]
theorem goodF (b j) {a c : Int} {N M : Nat} (hN : K (c - a) ≤ N) (hM : K (c - a) ≤ M) :
    good (A b j a c) (vl (evF b j N M) a c) = true := by
  rw [← stab b j hN hM]
  have h0 := ev_at (word b j N M) (4 * (N : Int)) 0 N0
  have h1 : evF b j N M = _ := h0
  have h5 := P_word b j N M
  have h6 := (fcore b j).pos
  have := inter b j N M (by simp only [K] at hN; omega) (by simp only [K] at hM; omega)
    (a - 4 * N) (c - 0) (by simp only [K] at hN; omega)
    (by rw [show rep V N ++ (core b j ++ rep V M) = word b j N M from rfl, h5]; simp only [K] at hM; omega)
  rw [← G_shift] at this
  rw [h1]; exact this

/-- the board when the ant is `N` wall periods before the corner -/
def B (b : Bool) (j N : Nat) (a c : Int) : Bool := par (A b j a c) (vl (evPast (K (c - a)) N) a c)
def S (b : Bool) (j N : Nat) : State := { black := B b j N, x := 4 * N, y := 0, dx := 0, dy := 1 }

theorem B_far (b j) {N : Nat} {a c : Int} (h : K (c - a) ≤ N) : B b j N a c = A b j a c := by
  rw [B, vl_off (past_off (by simp only [K] at h; omega))]; rfl
theorem B_eq (b j) (N m : Nat) (a c : Int) :
    B b j N a c = par (A b j a c) (vl (evPast (K (c - a) + m) N) a c) := by
  rw [show K (c - a) + m = m + K (c - a) by omega, past_add, vl_append,
    vl_off (past_off (n := m) (by simp only [K]; omega))]
  rfl
theorem follS (b j N M) : foll (word b j N M) (S b j N) := by
  apply foll_of_good
  intro a c
  have h := goodF b j (a := a) (c := c) (N := K (c - a) + N) (M := M + K (c - a)) (by omega) (by omega)
  rw [evF_past, evF_fut, vl_append, vl_append, good_append, good_append] at h
  simp only [Bool.and_eq_true] at h
  exact h.2.1
theorem follV (b j n N) : foll (rep V n) (S b j (n + N)) := by
  have h := follS b j (n + N) 0
  rw [word, rep_add, List.append_assoc] at h
  exact ((foll_append _ _ _).1 h).1
theorem len_rep (n) : (rep V n).length = 32 * n := by
  rw [rep_length, show V.length = 32 from rfl]; omega
theorem back (b j n N) : run (32 * n) (S b j (n + N)) = S b j N := by
  have h := good_of_foll _ _ (follV b j n N)
  rw [len_rep] at h
  obtain ⟨h1, h2⟩ := h
  have h3 : finS (rep V n) (S b j (n + N)) = (4 * (N : Int), 0, 0, 1) := fin_rep n N
  rw [h3] at h2
  simp only [Prod.mk.injEq] at h2
  obtain ⟨hx, hy, hdx, hdy⟩ := h2
  have hb : (run (32 * n) (S b j (n + N))).black = B b j N := by
    funext a c
    rw [(h1 a c).2, B_eq b j N n, past_add, vl_append, par_append]; rfl
  generalize run (32 * n) (S b j (n + N)) = z at *
  cases z; simp only [S] at *; simp [*]

/-! ## The two-sided orbit -/
def orb (b : Bool) (j : Nat) (t : Int) : State := run (t + 32 * t.natAbs).toNat (S b j t.natAbs)
theorem orb_eq (b j) {t : Int} {N : Nat} (h : t.natAbs ≤ N) :
    orb b j t = run (t + 32 * N).toNat (S b j N) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [show (t + 32 * ((n + t.natAbs : Nat) : Int)).toNat = 32 * n + (t + 32 * t.natAbs).toNat by omega,
    run_add, back]; rfl
theorem orb_step (b j t) : orb b j (t + 1) = step (orb b j t) := by
  rw [orb_eq b j (t := t + 1) (N := t.natAbs + 1) (by omega), orb_eq b j (t := t) (N := t.natAbs + 1) (by omega),
    show (t + 1 + 32 * ((t.natAbs + 1 : Nat) : Int)).toNat = (t + 32 * ((t.natAbs + 1 : Nat) : Int)).toNat + 1 by omega,
    run_add]; rfl

/-- The turn at time `t`: the corner word starts at time 0, with `V` for ever on both sides. -/
def letter (b : Bool) (j : Nat) (t : Int) : Bool :=
  if t < 0 then V.getD (t % 32).toNat R
  else if t < (core b j).length then (core b j).getD t.toNat R
  else V.getD ((t - (core b j).length) % 32).toNat R

theorem getD_left (u v : List Bool) (d : Bool) (n : Nat) (h : n < u.length) : (u ++ v).getD n d = u.getD n d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem getD_right (u v : List Bool) (d : Bool) (n : Nat) (h : u.length ≤ n) :
    (u ++ v).getD n d = v.getD (n - u.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]
theorem rep_getD : ∀ N n, n < 32 * N → (rep V N).getD n R = V.getD (n % 32) R
  | 0, n, h => by omega
  | N + 1, n, h => by
    have hl : V.length = 32 := rfl
    rw [rep]
    by_cases hn : n < 32
    · rw [getD_left _ _ _ _ (by omega), Nat.mod_eq_of_lt hn]
    · rw [getD_right _ _ _ _ (by omega), hl, rep_getD N (n - 32) (by omega)]
      congr 1; omega
theorem orb_turn (b j t) : (orb b j t).black (orb b j t).x (orb b j t).y = letter b j t := by
  have hN := len_rep t.natAbs
  rw [orb, foll_get _ _ _ (follS b j t.natAbs (t.natAbs + 1))
    (by simp only [word, List.length_append, len_rep]; omega)]
  rw [word, letter]
  by_cases h1 : t < 0
  · rw [if_pos h1, getD_left _ _ _ _ (by omega), rep_getD _ _ (by omega)]
    congr 1; omega
  · rw [if_neg h1, getD_right _ _ _ _ (by omega), hN]
    by_cases h2 : t < (core b j).length
    · rw [if_pos h2, getD_left _ _ _ _ (by omega)]; congr 1; omega
    · rw [if_neg h2, getD_right _ _ _ _ (by omega), rep_getD _ _ (by omega)]; congr 1; omega

theorem orb_past (b j) (a c t : Int) (h : t ≤ -(32 * K (c - a) : Int)) :
    (orb b j t).black a c = A b j a c := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (show K (c - a) ≤ t.natAbs by omega)
  rw [orb, hn, untouched _ _ _ a c (follV b j n (K (c - a))) (by rw [len_rep]; omega)
    (vl_off (past_off (n := n) (N := K (c - a)) (by simp only [K]; omega)))]
  exact B_far b j (by omega)
theorem orb_future (b j) (a c t : Int) (h : (core b j).length + 32 * K (c - a) ≤ t) :
    (orb b j t).black a c = A b j (a - 2) (c - 2) := by
  have hN : t.natAbs ≤ K (c - a) + t.natAbs := by omega
  have hf := follS b j (K (c - a) + t.natAbs) (K (c - a) + t.natAbs)
  rw [word_fut, foll_append] at hf
  have hl : (word b j (K (c - a) + t.natAbs) (K (c - a))).length
      = 32 * (K (c - a) + t.natAbs) + ((core b j).length + 32 * K (c - a)) := by
    simp [word, len_rep]
  have hg := good_of_foll _ _ hf.1
  have e1 : (t + 32 * ((K (c - a) + t.natAbs : Nat) : Int)).toNat
      = (word b j (K (c - a) + t.natAbs) (K (c - a))).length
        + (t - ((core b j).length + 32 * K (c - a))).toNat := by rw [hl]; omega
  rw [orb_eq b j hN, e1, run_add]
  have hq := hg.2
  rw [untouched _ _ _ a c hf.2 (by rw [len_rep]; omega)]
  · rw [(hg.1 a c).2]
    have h1 : (S b j (K (c - a) + t.natAbs)).black a c = A b j a c := B_far b j (by omega)
    have h2 : evS (word b j (K (c - a) + t.natAbs) (K (c - a))) (S b j (K (c - a) + t.natAbs))
        = evF b j (K (c - a) + t.natAbs) (K (c - a)) := rfl
    have h3 := stab b j (a := a) (c := c) (N := K (c - a) + t.natAbs) (M := K (c - a)) (by omega) (by omega)
    have h4 := stab b j (a := a - 2) (c := c - 2) (N := K (c - a) + t.natAbs) (M := K (c - a))
      (by simp only [K]; omega) (by simp only [K]; omega)
    rw [h1, h2, ← h3, col_fold, h4]
  · have h5 : evS (rep V t.natAbs) (run (word b j (K (c - a) + t.natAbs) (K (c - a))).length
        (S b j (K (c - a) + t.natAbs))) = evFut b j (K (c - a) + t.natAbs) (K (c - a)) t.natAbs := by
      generalize run (word b j (K (c - a) + t.natAbs) (K (c - a))).length (S b j (K (c - a) + t.natAbs)) = z at hq
      have h6 : finS (word b j (K (c - a) + t.natAbs) (K (c - a))) (S b j (K (c - a) + t.natAbs))
        = fin (word b j (K (c - a) + t.natAbs) (K (c - a))) (4 * ((K (c - a) + t.natAbs : Nat) : Int)) 0 0 1 := rfl
      rw [h6] at hq
      rw [evFut, ← hq]; rfl
    rw [h5]; exact vl_off (fut_off (by simp only [K]; omega))

theorem col_white (l : List Ev) (a c : Int) : ∃ k : Nat, ∀ n : Nat, k ≤ n → col l (a + n) (c + n) = false := by
  induction l with
  | nil => exact ⟨0, fun _ _ => rfl⟩
  | cons e l ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + (e.1 - a).natAbs, fun n hn => ?_⟩
    rw [col, hk n (by omega)]
    have : decide (e.2.1 - e.1 = c + n - (a + n) ∧ a + n < e.1 ∧ (e.1 - (a + n)) % 2 = 0) = false := by
      apply decide_eq_false; omega
    rw [this]; rfl
theorem A_white (b j) (a c : Int) : ∃ k : Nat, ∀ n : Nat, k ≤ n → A b j (a + n) (c + n) = false := by
  obtain ⟨k, hk⟩ := col_white (evF b j (K (c - a)) (K (c - a))) a c
  refine ⟨k, fun n hn => ?_⟩
  rw [A, show c + (n : Int) - (a + n) = c - a by omega]; exact hk n hn

/-! ## Translation and the final statement -/
def tr (d : Int) (s : State) : State :=
  { black := fun a c => s.black (a - d) (c - d), x := s.x + d, y := s.y + d, dx := s.dx, dy := s.dy }
theorem tr_step (d s) : step (tr d s) = tr d (step s) := by
  have e1 : s.x + d - d = s.x := by omega
  have e2 : s.y + d - d = s.y := by omega
  simp only [step, tr, e1, e2, State.mk.injEq, and_true]
  refine ⟨?_, by omega, by omega⟩
  funext a c
  by_cases h : a = s.x + d ∧ c = s.y + d
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

/-- **Both corner families reproduce themselves for every `j`.**
`wall` is a colouring of the whole plane, white far outside. For every lap `k` there is a complete
(two-sided infinite) trajectory `orbit k` of Langton's ant which
* makes the turns `... V V V (core b j) V V V ...`, the same ones on every lap;
* is the trajectory of lap 0 moved by `(2k, 2k)`; at time 0 (start of the corner) the ant of lap 0 is
  at the origin, facing north;
* finds the board `wall` moved by `(2k, 2k)` (every square has that colour at all early times), and
* leaves behind `wall` moved by `(2(k+1), 2(k+1))` (every square has that colour at all late times),
  which is exactly the board that lap `k + 1` finds. -/
theorem corner_laps (b : Bool) (j : Nat) :
    ∃ (wall : Int → Int → Bool) (orbit : Nat → Int → State),
      (∀ a c : Int, ∃ m : Nat, ∀ n : Nat, m ≤ n → wall (a + n) (c + n) = false) ∧
      ((orbit 0 0).x = 0 ∧ (orbit 0 0).y = 0 ∧ (orbit 0 0).dx = 0 ∧ (orbit 0 0).dy = 1) ∧
      ∀ k : Nat,
        (∀ t, orbit k (t + 1) = step (orbit k t)) ∧
        (∀ t, (orbit k t).black (orbit k t).x (orbit k t).y = letter b j t) ∧
        (∀ t, orbit k t = tr (2 * k) (orbit 0 t)) ∧
        (∀ a c, ∃ T : Int, ∀ t, t ≤ T → (orbit k t).black a c = wall (a - 2 * k) (c - 2 * k)) ∧
        (∀ a c, ∃ T : Int, ∀ t, T ≤ t →
          (orbit k t).black a c = wall (a - 2 * (k + 1 : Nat)) (c - 2 * (k + 1 : Nat))) := by
  refine ⟨A b j, fun k t => tr (2 * k) (orb b j t), A_white b j, ?_, fun k => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · simp [tr, orb, run, S]
  · intro t; simp only [orb_step, tr_step]
  · intro t
    have := orb_turn b j t
    simp only [tr]
    rw [show (orb b j t).x + 2 * (k : Int) - 2 * k = (orb b j t).x by omega,
      show (orb b j t).y + 2 * (k : Int) - 2 * k = (orb b j t).y by omega]; exact this
  · intro t; simp [tr]
  · intro a c
    exact ⟨_, fun t ht => orb_past b j (a - 2 * k) (c - 2 * k) t ht⟩
  · intro a c
    refine ⟨_, fun t ht => (orb_future b j (a - 2 * k) (c - 2 * k) t ht).trans ?_⟩
    congr 1 <;> omega

/-- the corner words, spelled out -/
theorem core_false (j) : core false j = rep Q j ++ C := rfl
theorem core_true (j) : core true j = V.take 22 ++ (rep Q j ++ C) := rfl
end ConcaveCorner
