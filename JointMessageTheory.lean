import JointChainNext
/-
Pairs of joints at free distances, part 1: how a pair of joints is put into a clean wall.

`JointChainTheory` and `JointChainRun` lengthen a verified run at clean pieces of wall. Here such a clean wall pass
`V ... V` is replaced by a pass with pairs of joints at given rows (`upI`). Outside 44 rows around each pair the ant makes
the same turns at the same squares (`vl_upI_out`); inside them the turns depend on this pair only (`vl_upI_in`).
Core library only, no `native_decide`.
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace JointMessage
open Langton JointChain

deriving instance DecidableEq for Wd

/-! ## The words -/
/-- the 32 turns of the wall -/
def vw : List Bool := [R,R,R,L,R,L,L,L,L,R,R,R,R,L,R,L,L,L,L,R,L,R,R,R,R,L,L,L,L,R,L,R]
/-- a joint on even and on odd laps -/
def j0 : List Bool := [R,R,R,L,R,L,R,R,L,L,L,L,R,R,L,L,L,L,R,R,L,R,R,R,R,L,R,L,L,L,L,R,L,R,R,R,R,L,L,L,L,R,L,R]
def j1 : List Bool := [R,R,R,L,R,L,L,L,L,R,R,R,R,L,R,R,L,R,R,R,R,L,R,L,L,R,L,R,R,R,R,L,R,L,L,L,L,R,R,R,R,L,R,R,R,R,L,R,L,R,L,
  R,R,R,R,L,R,R,R,R,L,L,L,L,R,L,L,R,R,R,R,L,L,R,L,R]
def jw (t : Bool) : List Bool := if t then j1 else j0
def tw (t : Bool) : Int := if t then 2 else 0
/-- one wall word upwards -/
def Vu : Wd := ⟨vw, 1, 0, 0, 4, 1, 0, -4, 0, -1, 4⟩
/-- 13 wall words upwards -/
def Vm : Wd := ⟨rep vw 13, 1, 0, 0, 52, 1, 0, -6, 0, -1, 52⟩
/-- the same way with a pair of joints -/
def Sg (t : Bool) : Wd := ⟨vw ++ (jw t ++ (rep vw 8 ++ (jw t ++ vw))), 1, 0, 0, 52, 1, 0, -6, 0, -1, 52⟩
theorem Vu_ok : Vu.ok = true := by decide +kernel
theorem Vm_ok : Vm.ok = true := by decide +kernel
theorem Sg_ok : ∀ t, (Sg t).ok = true
  | true => by decide +kernel
  | false => by decide +kernel

def vI (x y : Int) (N : Nat) : It := ⟨Vu, x, y, N, .above, .above, .above, .above, .above⟩
def sI (t : Bool) (x y : Int) : It := ⟨Sg t, x, y, 1, .above, .above, .above, .above, .above⟩
/-- parity of the lap, read off from the row in which the wall pass begins -/
def tb (r y : Int) : Bool := decide ((r - y) % 4 = 2)
theorem tb_row {r y : Int} (h : (r - y) % 2 = 0) : (r - 4 - tw (tb r y) - y) % 4 = 0 := by
  unfold tb tw
  by_cases h' : (r - y) % 4 = 2
  · simp only [h', decide_true, ite_true]; omega
  · simp only [h', decide_false, Bool.false_eq_true, ite_false]; omega
theorem tw_le (t : Bool) : 0 ≤ tw t ∧ tw t ≤ 2 := by cases t <;> decide

/-- a wall pass over `N` words with pairs of joints; `r` in the list is the row of the lower joint of a pair -/
def upI (x : Int) : Int → Nat → List Int → List It
  | y, N, [] => [vI x y N]
  | y, N, r :: rs => vI x y ((r - 4 - tw (tb r y) - y) / 4).toNat :: sI (tb r y) x (r - 4 - tw (tb r y)) ::
      upI x (r + 48 - tw (tb r y)) (N - ((r - 4 - tw (tb r y) - y) / 4).toNat - 13) rs

/-- rows of the pairs: at least 64 apart, all of the same residue, the last one is `hi` -/
def Last (hi : Int) : Int → List Int → Prop
  | p, [] => hi = p
  | p, r :: rs => p + 64 ≤ r ∧ r % 8 = 6 ∧ Last hi r rs
/-- the pairs fit into a pass from row `y` over `N` words -/
def Fit : Int → Nat → List Int → Prop
  | _, _, [] => True
  | y, N, r :: rs => y + 6 ≤ r ∧ (r - y) % 2 = 0 ∧ r + 48 ≤ y + 4 * N ∧
      Fit (r + 48 - tw (tb r y)) (N - ((r - 4 - tw (tb r y) - y) / 4).toNat - 13) rs

theorem Last.le {hi : Int} : ∀ {rs : List Int} {p : Int}, Last hi p rs → p ≤ hi
  | [], p, h => by cases h; exact Int.le_refl _
  | r :: rs, p, h => by have := Last.le h.2.2; have := h.1; omega
theorem Last.bd {hi : Int} : ∀ {rs : List Int} {p : Int}, Last hi p rs → ∀ r ∈ rs, p + 64 ≤ r ∧ r ≤ hi ∧ r % 8 = 6
  | [], p, _, r, hr => by cases hr
  | q :: rs, p, h, r, hr => by
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨h.1, h.2.2.le, h.2.1⟩
    · have := Last.bd h.2.2 r hr; have := h.1; omega
theorem Last.fit {hi : Int} : ∀ {rs : List Int} {p y : Int} {N : Nat}, Last hi p rs → y ≤ p + 58 → y % 2 = 0 → hi + 48 ≤ y + 4 * N → Fit y N rs
  | [], _, _, _, _, _, _, _ => trivial
  | r :: rs, p, y, N, h, h1, h2, h3 => by
    have a := h.1; have b := h.2.1; have c := h.2.2.le
    have e := tb_row (r := r) (y := y) (by omega)
    have t := tw_le (tb r y)
    refine ⟨by omega, by omega, by omega, Last.fit h.2.2 (by omega) ?_ (by omega)⟩
    · unfold tw; split <;> omega

theorem Is1 (P : Prop) : (1 = 1 ∨ P) := .inl rfl
theorem chained_upI (x : Int) : ∀ (rs : List Int) (y : Int) (N : Nat), Fit y N rs →
    Chained (upI x y N rs) (x, y, 1, 0) (x, y + 4 * N, 1, 0)
  | [], y, N, _ => by
    refine ⟨rfl, .inr ⟨rfl, rfl⟩, ?_⟩
    show (x + N * 0, y + N * 4, (1 : Int), (0 : Int)) = _
    exact q4 (by omega) (by omega)
  | r :: rs, y, N, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h
    have e := tb_row h2
    have t := tw_le (tb r y)
    have ih := chained_upI x rs _ _ h4
    refine ⟨rfl, .inr ⟨rfl, rfl⟩, ?_, .inl rfl, ?_⟩
    · show (x + (((r - 4 - tw (tb r y) - y) / 4).toNat : Int) * 0, y + (((r - 4 - tw (tb r y) - y) / 4).toNat : Int) * 4, (1 : Int), (0 : Int)) = (x, r - 4 - tw (tb r y), 1, 0)
      exact q4 (by omega) (by omega)
    · refine cast ?_ ih
      have e1 : ((x, r + 48 - tw (tb r y), 1, 0) : Q) = (x + ((1 : Nat) : Int) * 0, r - 4 - tw (tb r y) + ((1 : Nat) : Int) * 52, 1, 0) := q4 (by omega) (by omega)
      have e2 : ((x, r + 48 - tw (tb r y) + 4 * ((N - ((r - 4 - tw (tb r y) - y) / 4).toNat - 13 : Nat) : Int), 1, 0) : Q) = (x, y + 4 * N, 1, 0) := q4 rfl (by omega)
      rw [e1, e2]; rfl
theorem upI_ok (x : Int) : ∀ (rs : List Int) (y : Int) (N : Nat), ∀ i ∈ upI x y N rs, i.W.ok = true
  | [], y, N, i, hi => by obtain rfl := List.mem_singleton.1 hi; exact Vu_ok
  | r :: rs, y, N, i, hi => by
    rcases List.mem_cons.1 hi with rfl | hi
    · exact Vu_ok
    rcases List.mem_cons.1 hi with rfl | hi
    · exact Sg_ok _
    · exact upI_ok x rs _ _ i hi

/-! ## Which squares a pass visits -/
theorem vl_box {i : It} (hW : i.W.ok = true) {a b : Int}
    (h : ∀ j : Nat, j < i.N → a < i.x + j * i.W.ux + i.W.xl ∨ i.x + j * i.W.ux + i.W.xh < a ∨ b < i.y + j * i.W.uy + i.W.yl ∨ i.y + j * i.W.uy + i.W.yh < b) :
    vl i.E a b = [] := by
  rw [It.E, vl_flatMap, List.flatMap_eq_nil_iff]
  intro j hj
  apply vl_nil
  rintro e he ⟨h1, h2⟩
  have hb := Wd.bounds hW e he
  have := h j (List.mem_range.1 hj)
  omega
theorem vI_rows {x y : Int} {N : Nat} {a b : Int} (h : b < y - 1 ∨ y + 4 * N < b ∨ a < x - 4 ∨ x < a) : vl (vI x y N).E a b = [] := by
  apply vl_box Vu_ok
  intro j hj
  simp only [vI, Vu] at hj ⊢; omega
theorem sI_rows {t : Bool} {x y a b : Int} (h : b < y - 1 ∨ y + 52 < b ∨ a < x - 6 ∨ x < a) : vl (sI t x y).E a b = [] := by
  apply vl_box (Sg_ok t)
  intro j hj
  simp only [sI, Sg] at hj ⊢; omega
theorem evs_cons (i : It) (l : List It) (a b : Int) : vl (evs (i :: l)) a b = vl i.E a b ++ vl (evs l) a b := by
  rw [evs, List.flatMap_cons, vl_append]; rfl
theorem evs_one (i : It) (a b : Int) : vl (evs [i]) a b = vl i.E a b := by
  rw [evs_cons]; exact List.append_nil _
theorem upI_rows (x : Int) {a b : Int} : ∀ (rs : List Int) (y : Int) (N : Nat), Fit y N rs → (b < y - 1 ∨ a < x - 6 ∨ x < a) →
    vl (evs (upI x y N rs)) a b = []
  | [], y, N, _, h => by rw [upI, evs_one]; exact vI_rows (by omega)
  | r :: rs, y, N, hf, h => by
    obtain ⟨h1, h2, h3, h4⟩ := hf
    have e := tb_row h2
    have t := tw_le (tb r y)
    rw [upI, evs_cons, evs_cons, vI_rows (by omega), sI_rows (by omega), upI_rows x rs _ _ h4 (by omega)]; rfl

/-- a clean pass may be cut anywhere -/
theorem vI_split (x y : Int) (m n : Nat) (a b : Int) : vl (vI x y (m + n)).E a b = vl (vI x y m).E a b ++ vl (vI x (y + 4 * m) n).E a b := by
  rw [← vl_append]
  congr 1
  simp only [It.E, vI, List.range_add, List.flatMap_append, List.flatMap_map]
  congr 1
  apply flatMap_congr'
  intro j _
  congr 2 <;> simp only [Vu, Int.natCast_add] <;> omega

/-- turns at the square `(u, v)` when a pair at row 0 is passed, the ant starting in column 0 -/
def SV (t : Bool) (u v : Int) : List Bool := vl (ev (Sg t).w 0 (-4 - tw t) 1 0) u v
theorem one_word {W : Wd} (x y : Int) (c c' d d' e : Cl) (a b : Int) :
    vl (⟨W, x, y, 1, c, c', d, d', e⟩ : It).E a b = vl (ev W.w x y W.dx W.dy) a b := by
  have h := ev_shift W.w 0 0 W.dx W.dy x y
  simp only [Int.zero_add] at h
  rw [h, It.E, List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  simp
theorem ev_move (w : List Bool) (x y dx dy u v a b : Int) : vl (ev w (x + u) (y + v) dx dy) (a + u) (b + v) = vl (ev w x y dx dy) a b := by
  rw [ev_shift, vl_shift]
theorem sI_SV (t : Bool) (x r a b : Int) : vl (sI t x (r - 4 - tw t)).E a b = SV t (a - x) (b - r) := by
  rw [sI, one_word]
  have := ev_move (Sg t).w 0 (-4 - tw t) 1 0 x r (a - x) (b - r)
  rw [show (0 : Int) + x = x by omega, show -4 - tw t + r = r - 4 - tw t by omega, show a - x + x = a by omega, show b - r + r = b by omega] at this
  exact this
theorem rep_add (w : List Bool) (m : Nat) : ∀ n, rep w (n + m) = rep w n ++ rep w m
  | 0 => by rw [Nat.zero_add]; rfl
  | n + 1 => by rw [Nat.succ_add, rep, rep, rep_add w m n, List.append_assoc]
theorem vI_13 (x y a b : Int) : vl (vI x y 13).E a b = vl (ev (rep vw 13) x y 1 0) a b := by
  have h : fin vw 0 0 1 0 = (0, 4, 1, 0) := by decide +kernel
  have h2 := (rep_ev (hx := 1) (hy := 0) h 13 x y).1
  rw [h2]; rfl

/-- the squares of a wall pass outside the 44 rows: the same turns with and without the pair -/
def outb (t : Bool) : Bool := (List.range 7).all fun u : Nat => (List.range 60).all fun v : Nat =>
  decide (7 ≤ v ∧ v < 51) || decide (vl (ev (rep vw 13) 0 (-4 - tw t) 1 0) (-(u : Int)) ((v : Int) - 9) = SV t (-(u : Int)) ((v : Int) - 9))
theorem outb_ok : ∀ t, outb t = true
  | true => by decide +kernel
  | false => by decide +kernel
theorem out_eq (t : Bool) (x r a b : Int) (h : b < r - 2 ∨ r + 42 ≤ b) :
    vl (sI t x (r - 4 - tw t)).E a b = vl (vI x (r - 4 - tw t) 13).E a b := by
  have tl := tw_le t
  by_cases hb : (a < x - 6 ∨ x < a) ∨ (b < r - 9 ∨ r + 51 ≤ b)
  · rw [sI_rows (by omega), vI_rows (by omega)]
  · rw [sI_SV, vI_13]
    have := ev_move (rep vw 13) 0 (-4 - tw t) 1 0 x r (a - x) (b - r)
    rw [show (0 : Int) + x = x by omega, show -4 - tw t + r = r - 4 - tw t by omega, show a - x + x = a by omega, show b - r + r = b by omega] at this
    rw [this]
    have h1 := List.all_eq_true.1 (outb_ok t) (x - a).toNat (List.mem_range.2 (by omega))
    have h2 := List.all_eq_true.1 h1 (b - r + 9).toNat (List.mem_range.2 (by omega))
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h2
    have h3 := h2.resolve_left (by omega)
    rw [show -(((x - a).toNat : Nat) : Int) = a - x by omega, show (((b - r + 9).toNat : Nat) : Int) - 9 = b - r by omega] at h3
    exact h3.symm

/-- the 44 rows around a pair -/
def Win (r b : Int) : Prop := r - 2 ≤ b ∧ b < r + 42
instance (r b) : Decidable (Win r b) := by unfold Win; infer_instance

theorem vl_upI_out (x : Int) {a b : Int} : ∀ (rs : List Int) (y : Int) (N : Nat), Fit y N rs → (∀ r ∈ rs, ¬ Win r b) →
    vl (evs (upI x y N rs)) a b = vl (vI x y N).E a b
  | [], y, N, _, _ => by rw [upI, evs_one]
  | r :: rs, y, N, hf, h => by
    obtain ⟨h1, h2, h3, h4⟩ := hf
    have e := tb_row h2
    have t := tw_le (tb r y)
    have hw := h r (List.mem_cons_self ..)
    rw [upI, evs_cons, evs_cons, vl_upI_out x rs _ _ h4 (fun q hq => h q (List.mem_cons_of_mem _ hq)),
      out_eq _ _ _ _ _ (by unfold Win at hw; omega)]
    generalize hn : ((r - 4 - tw (tb r y) - y) / 4).toNat = n
    have e1 : r - 4 - tw (tb r y) = y + 4 * n := by omega
    have e2 : r + 48 - tw (tb r y) = y + 4 * n + 4 * (13 : Nat) := by omega
    rw [e1, e2, ← vI_split, ← vI_split, show n + (13 + (N - n - 13)) = N by omega]

theorem Fit.far {b : Int} : ∀ {rs : List Int} {y : Int} {N : Nat}, Fit y N rs → ∀ r ∈ rs, Win r b → y + 4 ≤ b
  | [], _, _, _, r, hr, _ => by cases hr
  | q :: rs, y, N, h, r, hr, hw => by
    rcases List.mem_cons.1 hr with rfl | hr
    · have := h.1; unfold Win at hw; omega
    · have := Fit.far h.2.2.2 r hr hw
      have := h.1; have := tw_le (tb q y); omega

/-- inside the 44 rows only the pair itself counts; `t` is the parity of the lap -/
theorem vl_upI_in (x : Int) {a b : Int} (t : Bool) : ∀ (rs : List Int) (y : Int) (N : Nat), Fit y N rs → (∀ r ∈ rs, tb r y = t ∧ r % 4 = 2) →
    ∀ r ∈ rs, Win r b → vl (evs (upI x y N rs)) a b = SV t (a - x) (b - r)
  | [], _, _, _, _, r, hr, _ => by cases hr
  | q :: rs, y, N, hf, ht, r, hr, hw => by
    obtain ⟨h1, h2, h3, h4⟩ := hf
    have e := tb_row h2
    have tl := tw_le (tb q y)
    have hq := ht q (List.mem_cons_self ..)
    rw [upI, evs_cons, evs_cons]
    rcases List.mem_cons.1 hr with rfl | hr
    · unfold Win at hw
      rw [vI_rows (by omega), upI_rows x rs _ _ h4 (by omega), sI_SV, List.append_nil, List.nil_append, hq.1]
    · have hb := h4.far r hr hw
      have hi : ∀ s ∈ rs, tb s (q + 48 - tw (tb q y)) = t ∧ s % 4 = 2 := by
        intro s hs
        have h5 := ht s (List.mem_cons_of_mem _ hs)
        refine ⟨?_, h5.2⟩
        rw [← h5.1]
        have h6 := h5.1.trans hq.1.symm
        have h7 := h5.2; have h8 := hq.2
        unfold tb tw at *
        congr 1
        apply propext
        split <;> rename_i hh <;> simp only [decide_eq_true_eq] at hh <;> constructor <;> intro _ <;> omega
      rw [vI_rows (by omega), sI_rows (by omega), vl_upI_in x t rs _ _ h4 hi r hr hw]; rfl
end JointMessage
