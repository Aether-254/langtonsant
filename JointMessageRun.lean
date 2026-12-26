import JointMessageTheory
/-
Pairs of joints at free distances, part 2: one block of laps on a board with pairs of joints in its wall, and the step
from one block to the next. Core library only, no `native_decide`.
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace JointMessage
open Langton hiding bd Rel bd_out
open JointChain

/-! ## The longer path -/
/-- the pieces that go up along the line `y2` get the pairs of joints -/
def sg (rs : List Int) (i : It) : List It := if i.b2 = .up then upI i.x i.y i.N rs else [i]
def path (F : Fam) (K : Par) (l : List It) (rs : List Int) : List It := (l.map (full F K)).flatMap (sg (rs.map (· + sY K)))

theorem chained_flat (f : It → List It) : ∀ (l : List It) (q e : Q), Chained l q e →
    (∀ i ∈ l, f i = [i] ∨ Chained (f i) (i.x, i.y, i.W.dx, i.W.dy) (i.x + i.N * i.W.ux, i.y + i.N * i.W.uy, i.W.ex, i.W.ey)) →
    Chained (l.flatMap f) q e
  | [], q, e, h, _ => h
  | i :: l, q, e, h, hf => by
    obtain ⟨rfl, hN, h⟩ := h
    have ih := chained_flat f l _ e h (fun j hj => hf j (List.mem_cons_of_mem _ hj))
    rw [List.flatMap_cons]
    rcases hf i (List.mem_cons_self ..) with h1 | h1
    · rw [h1]; exact ⟨rfl, hN, ih⟩
    · exact h1.append ih

/-- the finite facts about a base block: `lo` is the lowest row that a pair may touch, `top` bounds the clean wall -/
structure Ups (F : Fam) (l : List It) (lo top : Int) : Prop where
  up : ∀ i ∈ l, i.b2 = .up → i.W = Vu ∧ i.a1 = .above ∧ i.a2 = .above ∧ i.b1 = .above ∧ i.b3 = .below ∧
    i.y % 2 = 0 ∧ i.y + 4 ≤ lo ∧ top ≤ i.y + 4 * i.N ∧ -3 ≤ i.x
  off : ∀ i ∈ l, i.b2 ≠ .up → ∀ a b, -77 ≤ a → lo ≤ b → b < F.y2 → vl i.E a b = []

def boxb (y2 lo : Int) (i : It) : Bool :=
  let x' := i.x + ((i.N : Int) - 1) * i.W.ux
  let y' := i.y + ((i.N : Int) - 1) * i.W.uy
  (decide (i.x + i.W.xh < -77) && decide (x' + i.W.xh < -77)) || ((decide (i.y + i.W.yh < lo) && decide (y' + i.W.yh < lo)) ||
    (decide (y2 ≤ i.y + i.W.yl) && decide (y2 ≤ y' + i.W.yl)))
def upsb (F : Fam) (lo top : Int) (i : It) : Bool :=
  if i.b2 = .up then decide (i.W = Vu) && (decide (i.a1 = .above) && (decide (i.a2 = .above) && (decide (i.b1 = .above) && (decide (i.b3 = .below) &&
    (decide (i.y % 2 = 0) && (decide (i.y + 4 ≤ lo) && (decide (top ≤ i.y + 4 * i.N) && decide (-3 ≤ i.x))))))))
  else i.W.ok && boxb F.y2 lo i
theorem Ups.of {F : Fam} {l : List It} {lo top : Int} (h : l.all (upsb F lo top) = true) : Ups F l lo top := by
  refine ⟨fun i hi hu => ?_, fun i hi hu a b h1 h2 h3 => ?_⟩
  · have := List.all_eq_true.1 h i hi
    simp only [upsb, hu, ite_true, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  · have := List.all_eq_true.1 h i hi
    simp only [upsb, hu, ite_false, Bool.and_eq_true] at this
    refine vl_box this.1 fun j hj => ?_
    have hb := this.2
    simp only [boxb, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hb
    have hx := between (u := i.W.ux) hj
    have hy := between (u := i.W.uy) hj
    omega

theorem full_up {F : Fam} {K : Par} {i : It} {lo top : Int} (hu : i.b2 = .up) (h : i.W = Vu ∧ i.a1 = .above ∧ i.a2 = .above ∧ i.b1 = .above ∧ i.b3 = .below ∧
    i.y % 2 = 0 ∧ i.y + 4 ≤ lo ∧ top ≤ i.y + 4 * i.N ∧ -3 ≤ i.x) :
    (full F K i).b2 = .up ∧ (full F K i).W = Vu ∧ (full F K i).x = i.x + sX K ∧ (full F K i).y = i.y + sY K ∧ (full F K i).N = i.N + K.b2 := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
  refine ⟨hu, h1, ?_, ?_, ?_⟩
  · simp only [full, insX, insY, iS, h2, h3, Cl.fi, ite_true, sX]; omega
  · simp only [full, insX, insY, iS, h4, h5, hu, Cl.fi, ite_true, Bool.false_eq_true, ite_false, sY]
  · simp only [full, insX, insY, iN, h2, h3, h4, h5, hu, Cl.cross, ite_true, Bool.false_eq_true, ite_false]

theorem eta_up {i : It} (h : i.W = Vu) (a b : Int) : vl i.E a b = vl (vI i.x i.y i.N).E a b := by
  simp only [It.E, h, vI]

/-- the first column and the parity of every wall pass -/
def ups (l : List It) : List (Int × Bool) := l.filterMap fun i => if i.b2 = .up then some (i.x, decide (i.y % 4 = 0)) else none

/-- `Pairs`: the rows `rs` of the pairs, seen from the corner, fit into the clean wall -/
def Pairs (lo top : Int) (rs : List Int) : Prop := ∃ p hi, lo ≤ p + 62 ∧ hi ≤ top - 48 ∧ Last hi p rs

section
variable {F : Fam} {K : Par} {l : List It} {rs : List Int} {lo top : Int}
theorem last_shift (s : Int) (hs : s % 2 = 0) : ∀ {rs : List Int} {p hi y : Int} {N : Nat}, Last hi p rs → y ≤ p + 58 → y % 2 = 0 → hi + 48 ≤ y + 4 * N →
    Fit (y + s) N (rs.map (· + s))
  | [], _, _, _, _, _, _, _, _ => trivial
  | r :: rs, p, hi, y, N, h, h1, h2, h3 => by
    have a := h.1; have b := h.2.1; have c := h.2.2.le
    have e := tb_row (r := r) (y := y) (by omega)
    have t := tw_le (tb r y)
    have et : tb (r + s) (y + s) = tb r y := by unfold tb; rw [show r + s - (y + s) = r - y by omega]
    show Fit (y + s) N ((r + s) :: rs.map (· + s))
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [et, show r + s + 48 - tw (tb r y) = (r + 48 - tw (tb r y)) + s by omega, show r + s - 4 - tw (tb r y) - (y + s) = r - 4 - tw (tb r y) - y by omega]
    refine last_shift s hs h.2.2 (by omega) ?_ (by omega)
    unfold tw; split <;> omega

theorem fit_full (hU : Ups F l lo top) (hP : Pairs lo (top + 4 * K.b2) rs) {i : It} (hi : i ∈ l) (hu : i.b2 = .up) :
    Fit (full F K i).y (full F K i).N (rs.map (· + sY K)) := by
  have h := hU.up i hi hu
  obtain ⟨p, hi', h1, h3, h2⟩ := hP
  have f := full_up (F := F) (K := K) hu h
  rw [f.2.2.2.1, f.2.2.2.2]
  exact last_shift (sY K) (by unfold sY; omega) h2 (by omega) h.2.2.2.2.2.1 (by omega)

theorem path_ok (hl : ∀ i ∈ l, ItOK F i) : ∀ i ∈ path F K l rs, i.W.ok = true := by
  intro j hj
  obtain ⟨i, hi, hj⟩ := List.mem_flatMap.1 hj
  obtain ⟨i0, h0, rfl⟩ := List.mem_map.1 hi
  unfold sg at hj
  split at hj
  · exact upI_ok _ _ _ _ j hj
  · obtain rfl := List.mem_singleton.1 hj; exact (hl i0 h0).W

theorem path_chained (hF : F.Ok) (hl : ∀ i ∈ l, ItOK F i) {q e : Q} (hc : Chained l q e) (hf : FlagsOK l)
    (hU : Ups F l lo top) (hP : Pairs lo (top + 4 * K.b2) rs) :
    Chained (path F K l rs) (q.1 + sX K, q.2.1 + sY K, q.2.2) (e.1 + sX K, e.2.1 + sY K, e.2.2) := by
  refine chained_flat _ _ _ _ (chained_full hF K hl hc hf) fun j hj => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
  by_cases hu : i.b2 = .up
  · right
    have f := full_up (F := F) (K := K) hu (hU.up i hi hu)
    rw [sg, ite_eq_left f.1, f.2.1]
    refine cast ?_ (chained_upI (full F K i).x _ _ _ (fit_full hU hP hi hu))
    congr 1
    exact q4 (by simp only [Vu]; omega) (by simp only [Vu]; omega)
  · left; rw [sg, ite_eq_right (by exact hu)]

theorem GX_id (h : Std F) (K : Par) (a : Int) : (-30 ≤ GX F K a ∨ -30 ≤ a - sX K) → GX F K a = a - sX K := by
  simp only [GX, sX, h.x1, h.x2]; unfold g; (repeat' split) <;> omega
theorem GY_zone (h : Std F) (hp : F.p2 = 4) (K : Par) {b lo : Int} (h0 : -28 ≤ lo) (h1 : lo ≤ F.y2 - 4) (h2 : lo ≤ b - sY K) (h3 : b - sY K < F.y2 + 4 * K.b2) :
    lo ≤ GY F K b ∧ GY F K b < F.y2 := by
  have h4 := h.ok.2.2.1
  simp only [GY, sY, h.y1, hp] at *
  have e : g (-28) 4 K.b1 b = b - K.b1 * 4 := by unfold g; (repeat' split) <;> omega
  rw [e]
  have e2 : lo ≤ g F.y2 4 K.b2 (b - K.b1 * 4) ∧ g F.y2 4 K.b2 (b - K.b1 * 4) < F.y2 := by unfold g; (repeat' split) <;> omega
  rw [g_low (y := g F.y2 4 K.b2 (b - K.b1 * 4)) _ (by omega)]; exact e2

/-- squares away from the pairs, and to the left of their trails: as on the board without pairs -/
theorem vl_path_out (hF : Std F) (hl : ∀ i ∈ l, ItOK F i) (hU : Ups F l lo top) (hP : Pairs lo (top + 4 * K.b2) rs) {a b : Int}
    (h : (∀ r ∈ rs, ¬ Win r (b - sY K)) ∨ GX F K a < -77) : vl (evs (path F K l rs)) a b = vl (evs l) (GX F K a) (GY F K b) := by
  rw [← vl_evs hF.ok K l hl, path, evs, evs, List.flatMap_assoc, vl_flatMap, vl_flatMap]
  apply flatMap_congr'
  intro j hj
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
  show vl (evs (sg _ (full F K i))) a b = _
  by_cases hu : i.b2 = .up
  · have h0 := hU.up i hi hu
    have f := full_up (F := F) (K := K) hu h0
    rw [sg, ite_eq_left f.1, eta_up f.2.1]
    rcases h with h | h
    · refine vl_upI_out _ _ _ _ (fit_full hU hP hi hu) fun r hr => ?_
      obtain ⟨r0, h1, rfl⟩ := List.mem_map.1 hr
      have := h r0 h1; unfold Win at *; omega
    · have : a - sX K < -30 := by
        rcases (by omega : a - sX K < -30 ∨ -30 ≤ a - sX K) with h' | h'
        · exact h'
        · have := GX_id hF K a (.inr h'); omega
      rw [upI_rows _ _ _ _ (fit_full hU hP hi hu) (.inr (.inl (by rw [f.2.2.1]; omega))), vI_rows (by rw [f.2.2.1]; omega)]
  · rw [sg, ite_eq_right (by exact hu), evs_one]

/-- turns of all wall passes of a block at a square near a pair -/
def SS (us : List (Int × Bool)) (u v : Int) : List Bool := us.flatMap fun p => SV p.2 (u - p.1) v
theorem ups_cons (i : It) (l : List It) : ups (i :: l) = (if i.b2 = .up then [(i.x, decide (i.y % 4 = 0))] else []) ++ ups l := by
  unfold ups; rw [List.filterMap_cons]; split <;> rename_i h <;> split at h <;> simp_all

theorem vl_path_in (hF : Std F) (hp : F.p2 = 4) (hl : ∀ i ∈ l, ItOK F i) (hU : Ups F l lo top) (hP : Pairs lo (top + 4 * K.b2) rs) (hlo : -28 ≤ lo)
    (hlo' : lo ≤ F.y2 - 4) (ht : top - 6 ≤ F.y2) {a b r : Int} (hr : r ∈ rs) (hw : Win r (b - sY K)) (ha : -77 ≤ GX F K a) :
    vl (evs (path F K l rs)) a b = SS (ups l) (a - sX K) (b - sY K - r) := by
  obtain ⟨p, hi', hp1, hp3, hp2⟩ := id hP
  have hb := hp2.bd r hr
  have hz : lo ≤ GY F K b ∧ GY F K b < F.y2 := GY_zone hF hp K hlo hlo' (by unfold Win at hw; omega) (by unfold Win at hw; omega)
  have key : ∀ l' : List It, (∀ i ∈ l', i ∈ l) → vl (evs ((l'.map (full F K)).flatMap (sg (rs.map (· + sY K))))) a b = SS (ups l') (a - sX K) (b - sY K - r) := by
    intro l' h'
    induction l' with
    | nil => rfl
    | cons i l' ih =>
      have ih := ih fun j hj => h' j (List.mem_cons_of_mem _ hj)
      have hi := h' i (List.mem_cons_self ..)
      rw [List.map_cons, List.flatMap_cons, show ∀ u v : List It, evs (u ++ v) = evs u ++ evs v from fun u v => List.flatMap_append .., vl_append, ih, ups_cons]
      by_cases hu : i.b2 = .up
      · have h0 := hU.up i hi hu
        have f := full_up (F := F) (K := K) hu h0
        rw [sg, ite_eq_left f.1, ite_eq_left hu,
          vl_upI_in _ (decide (i.y % 4 = 0)) _ _ _ (fit_full hU hP hi hu) ?_ (r + sY K) (List.mem_map.2 ⟨r, hr, rfl⟩) (by unfold Win at *; omega),
          show b - (r + sY K) = b - sY K - r by omega, f.2.2.1, show a - (i.x + sX K) = a - sX K - i.x by omega]
        · rfl
        · intro s hs
          obtain ⟨s0, hs0, rfl⟩ := List.mem_map.1 hs
          have h7 := (hp2.bd s0 hs0).2.2
          have h6 := h0.2.2.2.2.2.1
          have h8 : sY K % 4 = 0 := by unfold sY; omega
          refine ⟨?_, by omega⟩
          rw [f.2.2.2.1]; unfold tb; congr 1; apply propext; constructor <;> intro _ <;> omega
      · have h9 : vl (full F K i).E a b = [] := by rw [vl_full hF.ok K (hl i hi)]; exact hU.off i hi hu _ _ ha hz.1 hz.2
        rw [sg, ite_eq_right (by exact hu), ite_eq_right hu, evs_one, h9]; rfl
  exact key l fun _ h => h
end

/-! ## The pattern of a pair, lap after lap -/
/-- `CN`: the board with the pattern around one pair whose lower joint is in row 22 -/
def Cb (CN : Nat) (a v : Int) : Bool := bd CN a (v + 22)
theorem good_app : ∀ (l l' : List Bool) (c : Bool), good c (l ++ l') = (good c l && good (par c l) l')
  | [], _, _ => by simp [good, par]
  | b :: l, l', c => by simp only [List.cons_append, good, par, good_app l l', Bool.and_assoc]
theorem par_app : ∀ (l l' : List Bool) (c : Bool), par c (l ++ l') = par (par c l) l'
  | [], _, _ => rfl
  | b :: l, l', c => by simp only [List.cons_append, par, par_app l l']
/-- the wall passes of four laps -/
def u4 : List (Int × Bool) := [(-3, false), (-1, true), (1, false), (3, true)]
theorem SV_nil {t : Bool} {u v : Int} (h : u < -6 ∨ 0 < u) : SV t u v = [] := by
  have := sI_SV t 0 0 u v
  rw [show u - 0 = u by omega, show v - 0 = v by omega] at this
  rw [← this]; exact sI_rows (by omega)
theorem SS_nil {u v : Int} (h : u < -9 ∨ 3 < u) : SS u4 u v = [] := by
  simp only [SS, u4, List.flatMap_cons, List.flatMap_nil]
  rw [SV_nil (by omega), SV_nil (by omega), SV_nil (by omega), SV_nil (by omega)]; rfl
def K1 : Par := ⟨2, 1, 4, 0, 0⟩
def F1 : Fam := ⟨-77, -30, -28, 92, 4, 112⟩
/-- one row of the pattern, before and after four laps -/
def patRow (CN v : Nat) : Bool := (List.range 190).all fun u : Nat =>
  let a := (u : Int) - 77; let w := (v : Int) - 2
  let c := Cb CN a w; let c' := Cb CN (GX F1 K1 (a + 8)) w
  if a < -9 ∨ 3 < a then c == c' else let s := SS u4 a w; good c s && (par c s == c')
def Pat (CN : Nat) : Prop := ∀ v, v < 44 → patRow CN v = true
theorem pat_step {CN : Nat} (h : Pat CN) (a v : Int) (ha : -77 ≤ a) (h1 : -2 ≤ v) (h2 : v < 42) :
    good (Cb CN a v) (SS u4 a v) = true ∧ par (Cb CN a v) (SS u4 a v) = Cb CN (GX F1 K1 (a + 8)) v := by
  by_cases hb : a < 113
  · have h3 := h (v + 2).toNat (by omega)
    have h4 := List.all_eq_true.1 h3 (a + 77).toNat (List.mem_range.2 (by omega))
    simp only [show (((a + 77).toNat : Nat) : Int) - 77 = a by omega, show (((v + 2).toNat : Nat) : Int) - 2 = v by omega] at h4
    split at h4
    · rename_i hs
      rw [SS_nil hs]; exact ⟨rfl, by rw [beq_iff_eq] at h4; exact h4⟩
    · rw [Bool.and_eq_true, beq_iff_eq] at h4; exact h4
  · rw [SS_nil (.inr (by omega))]
    refine ⟨rfl, ?_⟩
    have e : ¬ InW (GX F1 K1 (a + 8)) (v + 22) := by
      simp only [GX, F1, K1]; unfold InW g; (repeat' split) <;> omega
    show Cb CN a v = _
    rw [Cb, Cb, bd_out e, bd_out (by unfold InW; omega)]

/-- `n` times four laps -/
def uu : Nat → List (Int × Bool)
  | 0 => []
  | n + 1 => uu n ++ u4.map fun p : Int × Bool => (p.1 + 8 * (n : Int), p.2)
def KK (K : Par) (n : Nat) : Par := ⟨K.a1 + 2 * n, K.a2 + n, 0, 0, 0⟩
theorem SS_app (us vs : List (Int × Bool)) (u v : Int) : SS (us ++ vs) u v = SS us u v ++ SS vs u v := List.flatMap_append ..
theorem std1 : Std F1 := ⟨⟨by decide, by decide, by decide, by decide, .inl rfl⟩, rfl, rfl, rfl⟩
theorem GX_left {F : Fam} (hF : Std F) (K : Par) (a s : Int) (n : Nat) (hs : s = 8 * n) :
    -77 ≤ GX F K a ↔ -77 ≤ GX F (KK K n) (a + s) := by
  subst hs
  simp only [GX, KK, hF.x1, hF.x2]
  unfold g; constructor <;> intro _ <;> (repeat' split) <;> (repeat' split at *) <;> omega
theorem GX_F {F F' : Fam} (h : Std F) (h' : Std F') (K : Par) (a : Int) : GX F K a = GX F' K a := by simp only [GX, h.x1, h.x2, h'.x1, h'.x2]
theorem GX_K (F : Fam) {K K' : Par} (h1 : K.a1 = K'.a1) (h2 : K.a2 = K'.a2) (a : Int) : GX F K a = GX F K' a := by simp only [GX, h1, h2]

theorem pat_run {CN : Nat} (h : Pat CN) (K : Par) (a v : Int) (h1 : -2 ≤ v) (h2 : v < 42) (ha : -77 ≤ GX F1 K a) : ∀ n : Nat,
    good (Cb CN (GX F1 K a) v) (SS (uu n) (a - sX K) v) = true ∧
      par (Cb CN (GX F1 K a) v) (SS (uu n) (a - sX K) v) = Cb CN (GX F1 (KK K n) (a + 8 * n)) v
  | 0 => by
    refine ⟨rfl, ?_⟩
    show Cb CN _ v = _
    rw [GX_K F1 (K := K) (K' := KK K 0) rfl rfl, show a + 8 * ((0 : Nat) : Int) = a by omega]
  | n + 1 => by
    obtain ⟨i1, i2⟩ := pat_run h K a v h1 h2 ha n
    have hs := (GX_left std1 K a (8 * n) n rfl).1 ha
    generalize hA : a + 8 * (n : Int) = A at *
    have st := pat_step h (GX F1 (KK K n) A) v hs h1 h2
    have e : SS (u4.map fun p : Int × Bool => (p.1 + 8 * (n : Int), p.2)) (a - sX K) v = SS u4 (GX F1 (KK K n) A) v := by
      have eA : A - sX (KK K n) = a - sX K - 8 * n := by simp only [KK, sX]; omega
      have e0 : SS (u4.map fun p : Int × Bool => (p.1 + 8 * (n : Int), p.2)) (a - sX K) v = SS u4 (A - sX (KK K n)) v := by
        rw [eA]; simp only [SS, List.flatMap_map]
        apply flatMap_congr'; intro p _; congr 1; omega
      rw [e0]
      by_cases hg : -30 ≤ A - sX (KK K n)
      · rw [GX_id std1 _ _ (.inr hg)]
      · have : ¬ -30 ≤ GX F1 (KK K n) A := fun h' => hg (by have := GX_id std1 (KK K n) A (.inl h'); omega)
        rw [SS_nil (.inl (by omega)), SS_nil (.inl (by omega))]
    have e2 : GX F1 K1 (GX F1 (KK K n) A + 8) = GX F1 (KK K (n + 1)) (a + 8 * ((n + 1 : Nat) : Int)) := by
      obtain ⟨δ, d1, d2, -⟩ := hX (K := KK K n) (K' := KK K (n + 1)) (K0 := K1) std1 std1 (n := 2) (m := 1) (s := 8) rfl rfl
        (by simp only [KK]; omega) (by simp only [KK]; omega) rfl rfl A
      rw [d1, ← d2, ← hA]; congr 1; omega
    rw [uu, SS_app, good_app, par_app, i1, i2, e, st.1, st.2, e2]
    exact ⟨rfl, rfl⟩

/-! ## Boards -/
/-- the four extra black squares of a pair, seen from its lower joint -/
def Ex (a b : Int) : Bool :=
  decide (a = -11 ∧ b = -2) || (decide (a = -11 ∧ b = 2) || (decide (a = 21 ∧ b = 34) || decide (a = 24 ∧ b = 37)))
theorem Ex_spec {a b : Int} (h : Ex a b = true) : -11 ≤ a ∧ a ≤ 24 ∧ -2 ≤ b ∧ b ≤ 37 := by
  simp only [Ex, Bool.or_eq_true, decide_eq_true_eq] at h; omega

/-- `t` is the board of the family `F` with `K` inserted periods, moved by `(ox, oy)`, and with pairs of joints in the
rows `rs`; nothing is said about squares marked in `D` -/
structure Rp (CN : Nat) (F : Fam) (D N : Nat) (K : Par) (rs : List Int) (ox oy : Int) (t : State) : Prop where
  ps : pos t = (24 + sX K + ox, sY K + oy, 0, 1)
  col : ∀ a b, ((∀ r ∈ rs, ¬ Win r (b - sY K)) ∨ GX F K a < -77) → bd D (GX F K a) (GY F K b) = false →
    t.black (a + ox) (b + oy) = bd N (GX F K a) (GY F K b)
  win : ∀ r ∈ rs, ∀ a b, Win r (b - sY K) → -77 ≤ GX F K a →
    t.black (a + ox) (b + oy) = (Cb CN (GX F K a) (b - sY K - r) || Ex (a - sX K - r) (b - sY K - r))

/-- the turns of a block -/
def turns (F : Fam) (l : List It) (K : Par) (rs : List Int) : List Bool := words (path F K l rs)

/-- one block of laps -/
theorem Rp.block {CN : Nat} {F : Fam} (hF : Std F) (hp : F.p2 = 4) {D N N' p' d' m : Nat} {l : List It} {e : Q} {lo top : Int}
    (G : Good F D l (24, 0, 0, 1) e N 41680 0 N' p' d') (hU : Ups F l lo top) (hu : ups l = uu m) (hC : Pat CN)
    (hlo : -28 ≤ lo) (hlo' : lo ≤ F.y2 - 4) (ht : top - 6 ≤ F.y2) (hm : 8 * (m : Int) + 9 ≤ lo)
    {K : Par} {rs : List Int} {ox oy : Int} {t : State} (hP : Pairs lo (top + 4 * K.b2) rs) (h : Rp CN F D N K rs ox oy t) :
    let W := turns F l K rs
    foll W t ∧ pos (run W.length t) = (e.1 + sX K + ox, e.2.1 + sY K + oy, e.2.2) ∧
    (∀ a b, ((∀ r ∈ rs, ¬ Win r (b - sY K)) ∨ GX F K a < -77) → bd D (GX F K a) (GY F K b) = false →
      (run W.length t).black (a + ox) (b + oy) = bd N' (GX F K a) (GY F K b)) ∧
    ∀ r ∈ rs, ∀ a b, Win r (b - sY K) → -77 ≤ GX F K a →
      (run W.length t).black (a + ox) (b + oy) = (Cb CN (GX F (KK K m) (a + 8 * m)) (b - sY K - r) || Ex (a - sX K - r) (b - sY K - r)) := by
  intro W
  let s : State := { black := bd N, x := 24, y := 0, dx := 0, dy := 1 }
  have hs : Rel N 41680 0 s := ⟨fun _ _ => rfl, rfl, rfl, by decide, rfl, rfl⟩
  obtain ⟨hf, hr, hv⟩ := G.leg s hs
  have es : evS (words l) s = evs l := (chained_ev l _ e (fun i hi => (G.ok i hi).W) G.ch).1
  rw [es] at hv
  have h2 := chained_ev _ _ _ (path_ok (K := K) (rs := rs) G.ok) (path_chained hF.ok G.ok G.ch G.fl hU hP)
  have hps := h.ps
  simp only [pos, Prod.mk.injEq] at hps
  obtain ⟨p1, p2, p3, p4'⟩ := hps
  have et : evS W t = (evs (path F K l rs)).map (sh ox oy) := by
    rw [← h2.1, ← ev_shift]
    rw [evS, p1, p2, p3, p4']
    show ev W _ _ _ _ = ev W (24 + sX K + ox) (0 + sY K + oy) 0 1
    rw [Int.zero_add]
  have ft : finS W t = (e.1 + sX K + ox, e.2.1 + sY K + oy, e.2.2) := by
    have := fin_shift W (24 + sX K) (0 + sY K) 0 1 ox oy
    have h3 := h2.2
    change fin W (24 + sX K) (0 + sY K) 0 1 = _ at h3
    rw [h3, Int.zero_add] at this
    rw [finS, p1, p2, p3, p4', this]
  have hv' : ∀ a b, vl (evS W t) (a + ox) (b + oy) = vl (evs (path F K l rs)) a b := by intro a b; rw [et, vl_shift]
  have gs := good_of_foll _ _ hf
  rw [es] at gs
  -- a square away from the pairs
  have k1 : ∀ a b, ((∀ r ∈ rs, ¬ Win r (b - sY K)) ∨ GX F K a < -77) → vl (evs l) (GX F K a) (GY F K b) ≠ [] →
      t.black (a + ox) (b + oy) = bd N (GX F K a) (GY F K b) := by
    intro a b hc hz
    exact h.col a b hc (hv _ _ hz).2
  -- a square near a pair
  have k2 : ∀ r ∈ rs, ∀ a b, Win r (b - sY K) → -77 ≤ GX F K a → SS (ups l) (a - sX K) (b - sY K - r) ≠ [] → Ex (a - sX K - r) (b - sY K - r) = false := by
    intro r hr a b _ _ hz
    rw [Bool.eq_false_iff]; intro he
    have he := Ex_spec he
    obtain ⟨p, hi', hp1, hp3, hp2⟩ := id hP
    have hb := hp2.bd r hr
    apply hz
    rw [hu]
    have : ∀ n : Nat, n ≤ m → SS (uu n) (a - sX K) (b - sY K - r) = [] := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn
        rw [uu, SS_app, ih (by omega)]
        simp only [SS, u4, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil]
        rw [SV_nil (by omega), SV_nil (by omega), SV_nil (by omega), SV_nil (by omega)]; rfl
    exact this m (Nat.le_refl _)
  have k3 : ∀ r ∈ rs, ∀ a b, Win r (b - sY K) → -77 ≤ GX F K a →
      good (Cb CN (GX F K a) (b - sY K - r)) (SS (ups l) (a - sX K) (b - sY K - r)) = true ∧
      par (Cb CN (GX F K a) (b - sY K - r)) (SS (ups l) (a - sX K) (b - sY K - r)) = Cb CN (GX F (KK K m) (a + 8 * m)) (b - sY K - r) := by
    intro r hr a b hw ha
    rw [GX_F hF std1] at ha ⊢
    rw [GX_F hF std1, hu]
    unfold Win at hw
    exact pat_run hC K a _ (by omega) (by omega) ha m
  have dich : ∀ a b, ((∀ r ∈ rs, ¬ Win r (b - sY K)) ∨ GX F K a < -77) ∨ ∃ r ∈ rs, Win r (b - sY K) ∧ -77 ≤ GX F K a := by
    intro a b
    by_cases h1 : ∃ r ∈ rs, Win r (b - sY K)
    · obtain ⟨r, hr, hw⟩ := h1
      rcases (by omega : GX F K a < -77 ∨ -77 ≤ GX F K a) with h2 | h2
      · exact .inl (.inr h2)
      · exact .inr ⟨r, hr, hw, h2⟩
    · exact .inl (.inl fun r hr hw => h1 ⟨r, hr, hw⟩)
  have hft : foll W t := by
    apply foll_of_good
    intro a b
    have h0 := hv' (a - ox) (b - oy)
    rw [show a - ox + ox = a by omega, show b - oy + oy = b by omega] at h0
    rw [h0]
    rcases dich (a - ox) (b - oy) with hc | ⟨r, hr, hw, ha⟩
    · rw [vl_path_out hF G.ok hU hP hc]
      by_cases hz : vl (evs l) (GX F K (a - ox)) (GY F K (b - oy)) = []
      · rw [hz]; rfl
      · have := k1 _ _ hc hz
        rw [show a - ox + ox = a by omega, show b - oy + oy = b by omega] at this
        rw [this]; exact (gs.1 _ _).1
    · rw [vl_path_in hF hp G.ok hU hP hlo hlo' ht hr hw ha]
      by_cases hz : SS (ups l) (a - ox - sX K) (b - oy - sY K - r) = []
      · rw [hz]; rfl
      · have := h.win r hr _ _ hw ha
        rw [k2 r hr _ _ hw ha hz, Bool.or_false, show a - ox + ox = a by omega, show b - oy + oy = b by omega] at this
        rw [this]; exact (k3 r hr _ _ hw ha).1
  have gt := good_of_foll _ _ hft
  refine ⟨hft, gt.2.trans ft, fun a b hc hd => ?_, fun r hr a b hw ha => ?_⟩
  · rw [(gt.1 _ _).2, hv', vl_path_out hF G.ok hU hP hc, h.col a b hc hd, ← hr.b, (gs.1 _ _).2]
  · rw [(gt.1 _ _).2, hv', vl_path_in hF hp G.ok hU hP hlo hlo' ht hr hw ha, h.win r hr a b hw ha, ← (k3 r hr a b hw ha).2]
    by_cases hz : SS (ups l) (a - sX K) (b - sY K - r) = []
    · rw [hz]; rfl
    · rw [k2 r hr a b hw ha hz, Bool.or_false, Bool.or_false]
end JointMessage
