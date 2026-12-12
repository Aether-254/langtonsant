import S120EdgeSquares

/-!
# A sharper fixed-span period cap via disjoint boundary squares

On either side, if a wall carries a visits, the first inner cut carries
at most 3a in each direction. On the next cut the bound is 5a+m, not
9a+m: the disjoint bounces of S120 consume two ports each on the second
inner layer. The argument only uses the actual rank-colour law and the
cyclic phase successor bijection. No external certificate or hypotheses
on occupied lanes are required.
-/

namespace LangtonsAnt.S120
open DiagonalMultipleLanes TwoCellDiagonal

variable {P i j m : Nat} {w : Nat → Bool}

def hit (b : Bool) : Nat := if b then 1 else 0

def tot (P : Nat) (f : Nat → Nat) : Nat := ((List.range P).map f).sum

theorem tot_succ (n : Nat) (f : Nat → Nat) :
    tot (n+1) f = tot n f + f n := by simp [tot, List.range_succ]

theorem tot_const (P n : Nat) : tot P (fun _ => n) = P*n := by
  induction P with
  | zero => simp [tot]
  | succ p ih => rw [tot_succ, ih, Nat.succ_mul]

theorem tot_add (P : Nat) (f g : Nat → Nat) :
    tot P f + tot P g = tot P (fun i => f i + g i) := by
  induction P with
  | zero => simp [tot]
  | succ p ih =>
    rw [tot_succ, tot_succ, tot_succ, ← ih]
    omega

theorem tot_mul (P k : Nat) (f : Nat → Nat) :
    k * tot P f = tot P (fun i => k * f i) := by
  induction P with
  | zero => simp [tot]
  | succ p ih => rw [tot_succ, Nat.mul_add, ih, tot_succ]

theorem tot_le {f g : Nat → Nat} (h : ∀ i, i < P → f i ≤ g i) :
    tot P f ≤ tot P g := by
  induction P with
  | zero => simp [tot]
  | succ p ih =>
    rw [tot_succ, tot_succ]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h p (by omega))

theorem tot_eq {f g : Nat → Nat} (h : ∀ i, i < P → f i = g i) :
    tot P f = tot P g := by
  apply congrArg List.sum
  exact List.map_congr_left (fun i hi => h i (List.mem_range.mp hi))

theorem counted_tot (P : Nat) (f : Nat → Bool) :
    counted P f = tot P (fun i => hit (f i)) := by
  induction P with
  | zero => simp [counted,tot]
  | succ p ih =>
    rw [tot_succ, ← ih]
    cases hf : f p <;> simp [counted, List.range_succ, hf, hit]

def rankZero (P : Nat) (w : Nat → Bool) (L : Int) (i : Nat) : Bool :=
  onLayer w L i && decide (Drift.stableRank P w i = 0)

def posColor (P : Nat) (w : Nat → Bool) (L : Int) (b : Bool) (i : Nat) : Bool :=
  colored w L b i && decide (0 < Drift.stableRank P w i)

def priorRank (P : Nat) (w : Nat → Bool) (i : Nat) : Nat :=
  classPhaseAtRank (wordDrift P w) P w (wordPos w i) (Drift.stableRank P w i - 1)

theorem priorRank_spec (h : ConsistentWord P w) (hi : i < P)
    (hr : 0 < Drift.stableRank P w i) :
    let a := priorRank P w i
    a < P ∧ Drift.SameClass (wordDrift P w) (wordPos w a) (wordPos w i) ∧
      Drift.stableRank P w a + 1 = Drift.stableRank P w i ∧ w a = !w i := by
  have him : i ∈ Drift.classPhases (wordDrift P w) P w (wordPos w i) :=
    Drift.mem_classPhases.mpr ⟨hi, Drift.SameClass.refl _ _⟩
  have hlt := Drift.stableRank_lt_class_length rfl h.2.1 him
  have hlt' : Drift.stableRank P w i - 1 <
      (Drift.classPhases (wordDrift P w) P w (wordPos w i)).length := by omega
  obtain ⟨ham, har⟩ := classPhaseAtRank_spec rfl h.2.1 hlt'
  obtain ⟨ha, hc⟩ := Drift.mem_classPhases.mp ham
  dsimp only [priorRank]
  refine ⟨ha, hc, by omega, ?_⟩
  rw [Drift.consistentWord_stableRank_color h ha, Drift.consistentWord_stableRank_color h hi, har]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

theorem posColor_le (h : ConsistentWord P w) (hv : layer (wordDrift P w) = 0)
    (L : Int) (b : Bool) :
    counted P (posColor P w L b) ≤ counted P (colored w L (!b)) := by
  apply image_bound (priorRank P w)
  · intro i hi hq
    simp only [posColor, colored, onLayer, Bool.and_eq_true, decide_eq_true_eq] at hq
    obtain ⟨ha,hc,_,hw⟩ := priorRank_spec h hi hq.2
    have hl := (layer_eq_of_sameClass hv hc).trans hq.1.1
    exact List.mem_filter.mpr ⟨List.mem_range.mpr ha, by simp [colored, onLayer, hl, hw, hq.1.2]⟩
  · intro i hi hqi j hj hqj he
    simp only [posColor, Bool.and_eq_true, decide_eq_true_eq] at hqi hqj
    obtain ⟨_,hci,hri,_⟩ := priorRank_spec h hi hqi.2
    obtain ⟨_,hcj,hrj,_⟩ := priorRank_spec h hj hqj.2
    rw [he] at hci hri
    exact Drift.stableRank_injective_on_class rfl h.2.1
      (Drift.mem_classPhases.mpr ⟨hi, hci.symm.trans hcj⟩)
      (Drift.mem_classPhases.mpr ⟨hj, Drift.SameClass.refl _ _⟩) (hri.symm.trans hrj)

theorem rankZero_le (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) (L : Int) :
    counted P (rankZero P w L) ≤ m := by
  suffices counted P (rankZero P w L) ≤ (List.range m).length by simpa
  let lane := fun i => ((wordPos w i).1 % (m : Int)).toNat
  have hm' : (m : Int) ≠ 0 := by omega
  apply image_bound lane
  · intro i _ _
    apply List.mem_range.mpr
    have := Int.emod_lt_of_pos (wordPos w i).1 (show (0 : Int) < m by omega)
    dsimp [lane]
    omega
  · intro i hi hqi j hj hqj he
    simp only [rankZero, onLayer, Bool.and_eq_true, decide_eq_true_eq] at hqi hqj
    have hci := Int.emod_nonneg (wordPos w i).1 hm'
    have hcj := Int.emod_nonneg (wordPos w j).1 hm'
    dsimp [lane] at he
    have hc := (sameClass_diagDrift_iff hm (wordPos w i) (wordPos w j)).mpr
      ⟨hqi.1.trans hqj.1.symm, by omega⟩
    exact Drift.stableRank_injective_on_class hd (diagDrift_ne_zero hm)
      (Drift.mem_classPhases.mpr ⟨hi,hc⟩)
      (Drift.mem_classPhases.mpr ⟨hj, Drift.SameClass.refl _ _⟩) (hqi.2.trans hqj.2.symm)

theorem black_le_white (h : ConsistentWord P w) (hv : layer (wordDrift P w) = 0) (L : Int) :
    counted P (colored w L true) ≤ counted P (colored w L false) := by
  apply Nat.le_trans _ (posColor_le h hv L true)
  rw [counted_tot, counted_tot]
  apply tot_le
  intro i hi
  by_cases hz : Drift.stableRank P w i = 0
  · have hc := Drift.consistentWord_stableRank_color h hi
    rw [hz] at hc
    simp [hit, colored, posColor, hc, hz]
  · simp [posColor, Nat.pos_of_ne_zero hz]

theorem white_le_black_add_m (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) (L : Int) :
    counted P (colored w L false) ≤ counted P (colored w L true) + m := by
  have hv : layer (wordDrift P w) = 0 := by rw [hd, layer_diagDrift]
  refine Nat.le_trans ?_ (Nat.add_le_add (posColor_le h hv L false) (rankZero_le hm hd L))
  rw [counted_tot, counted_tot, counted_tot, tot_add]
  apply tot_le
  intro i _
  by_cases hz : Drift.stableRank P w i = 0
  · cases h0 : onLayer w L i <;> cases hw : w i <;>
      simp [posColor, rankZero, colored, hit, h0, hw, hz]
  · simp [posColor, rankZero, Nat.pos_of_ne_zero hz, hz, hit]

theorem wall_le_m (t : Bool) (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) :
    counted P (onLayer w (wall t P w)) ≤ m := by
  refine Nat.le_trans ?_ (rankZero_le hm hd (wall t P w))
  have hv : layer (wordDrift P w) = 0 := by rw [hd, layer_diagDrift]
  rw [counted_tot, counted_tot]
  apply tot_le
  intro i hi
  cases ho : onLayer w (wall t P w) i
  · simp [hit]
  · have hl : layer (wordPos w i) = wall t P w := of_decide_eq_true ho
    have hr : Drift.stableRank P w i = 0 := by
      cases t
      · exact (botLayer_phase_rigid_of_layer_zero h hv hi hl).1
      · exact (topLayer_phase_rigid_of_layer_zero h hv hi hl).1
    simp [rankZero, ho, hr]

-- The two types of ports on a layer, distinguished by the sign of the step.
def arrive (d : Int) (w : Nat → Bool) (L : Int) (i : Nat) : Bool :=
  onLayer w L i && decide (layerDelta (inDir w i) = d)
def leave (d : Int) (w : Nat → Bool) (L : Int) (i : Nat) : Bool :=
  onLayer w L i && decide (layerDelta (outDir w i) = d)

theorem arrive_prev (h : ConsistentWord P w)
    (hv : layer (wordDrift P w) = 0) (d L : Int) :
    counted P (arrive d w (L + d)) ≤ counted P (leave d w L) := by
  apply image_bound (prevPhase P)
  · intro i hi ha
    simp only [arrive, onLayer, Bool.and_eq_true, decide_eq_true_eq] at ha
    have hL := layer_wordPos_prevPhase_of_layer_zero h.1 hv hi
    rw [ha.2, ha.1] at hL
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (prevPhase_lt hi),
      by simp [leave, onLayer, outDir_prevPhase h.1 hi, ha.2]; omega⟩
  · intro i hi _ j hj _ he
    have he' := congrArg (nextPhase P) he
    rwa [nextPhase_prevPhase hi, nextPhase_prevPhase hj] at he'

theorem leave_next (h : ConsistentWord P w)
    (hv : layer (wordDrift P w) = 0) (d L : Int) :
    counted P (leave d w L) ≤ counted P (arrive d w (L + d)) := by
  apply image_bound (nextPhase P)
  · intro i hi ha
    simp only [leave, onLayer, Bool.and_eq_true, decide_eq_true_eq] at ha
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (nextPhase_lt h.pos_period),
      by simp [arrive, onLayer, inDir_nextPhase h.1 hi, layer_wordPos_nextPhase_of_layer_zero hv hi,
        ha.1, ha.2]⟩
  · intro i hi _ j hj _ he
    exact UnitDiagonalMatching.succ_injective hi hj he

theorem split_color (P : Nat) (w : Nat → Bool) (L : Int) :
    counted P (onLayer w L) = counted P (colored w L true) + counted P (colored w L false) := by
  rw [counted_tot, counted_tot, counted_tot, tot_add]
  apply tot_eq
  intro i _
  unfold colored
  cases onLayer w L i <;> cases w i <;> rfl

theorem split_arrivals (t : Bool) (P : Nat) (w : Nat → Bool) (L : Int) :
    counted P (onLayer w L) =
      counted P (arrive (sgn t) w L) + counted P (arrive (-sgn t) w L) := by
  rw [counted_tot, counted_tot, counted_tot, tot_add]
  apply tot_eq
  intro i _
  unfold arrive
  cases onLayer w L i <;> cases inDir w i <;> cases t <;> rfl

theorem split_departures (t : Bool) (P : Nat) (w : Nat → Bool) (L : Int) :
    counted P (onLayer w L) =
      counted P (leave (-sgn t) w L) + counted P (leave (sgn t) w L) := by
  rw [counted_tot, counted_tot, counted_tot, tot_add]
  apply tot_eq
  intro i _
  unfold leave
  cases onLayer w L i <;> cases outDir w i <;> cases t <;> rfl

theorem even_white_ports (t : Bool) (P : Nat) (w : Nat → Bool) {L : Int} (he : L % 2 = 0) :
    counted P (colored w L false) ≤
      counted P (arrive (sgn t) w L) + counted P (leave (-sgn t) w L) := by
  rw [counted_tot, counted_tot, counted_tot, tot_add]
  apply tot_le
  intro i _
  unfold arrive leave colored outDir
  cases ho : onLayer w L i
  · simp [hit]
  · have ha := inDir_horizontal_eq w i
    rw [show layer (wordPos w i) = L from of_decide_eq_true ho, he] at ha
    cases t <;> cases hd : inDir w i <;> cases w i <;> rw [hd] at ha <;>
      first | contradiction | decide

/-- On odd layers black visits take one wall port each; white visits
take either zero or two, with two precisely for the wall-facing bounces. -/
theorem odd_black_ports (t : Bool) (P : Nat) (w : Nat → Bool) {L : Int} (he : L % 2 = 1) :
    counted P (colored w L true) + 2 * counted P (bounce t w L) =
      counted P (arrive (sgn t) w L) + counted P (leave (-sgn t) w L) := by
  rw [counted_tot, counted_tot, counted_tot, counted_tot, tot_mul, tot_add, tot_add]
  apply tot_eq
  intro i _
  unfold bounce arrive leave colored outDir
  cases ho : onLayer w L i
  · simp [hit]
  · have ha := inDir_horizontal_eq w i
    rw [show layer (wordPos w i) = L from of_decide_eq_true ho, he] at ha
    cases t <;> cases hd : inDir w i <;> cases w i <;> rw [hd] at ha <;>
      first | contradiction | rfl

/-- Both directions of traffic across the cut between L and L + sgn t. -/
def CutBound (t : Bool) (P : Nat) (w : Nat → Bool) (L : Int) (n : Nat) : Prop :=
  counted P (arrive (-sgn t) w L) ≤ n ∧ counted P (leave (sgn t) w L) ≤ n

theorem wall_bound (t : Bool) (P : Nat) (w : Nat → Bool) :
    CutBound t P w (wall t P w) (counted P (onLayer w (wall t P w))) := by
  have ha := split_arrivals t P w (wall t P w)
  have hd := split_departures t P w (wall t P w)
  unfold CutBound
  omega

theorem CutBound.weaken {t : Bool} {L : Int} {a b : Nat}
    (h : CutBound t P w L a) (hab : a ≤ b) : CutBound t P w L b :=
  ⟨Nat.le_trans h.1 hab, Nat.le_trans h.2 hab⟩

theorem outer_ports {t : Bool} {L : Int} {a : Nat}
    (h : ConsistentWord P w) (hv : layer (wordDrift P w) = 0)
    (hb : CutBound t P w L a) :
    counted P (arrive (sgn t) w (L + sgn t)) ≤ a ∧
    counted P (leave (-sgn t) w (L + sgn t)) ≤ a := by
  refine ⟨Nat.le_trans (arrive_prev h hv _ _) hb.2, ?_⟩
  have hx := leave_next h hv (-sgn t) (L + sgn t)
  rw [show L + sgn t + -sgn t = L by omega] at hx
  exact Nat.le_trans hx hb.1

theorem even_step {t : Bool} {L : Int} {a : Nat}
    (h : ConsistentWord P w) (hv : layer (wordDrift P w) = 0)
    (hb : CutBound t P w L a) (he : (L + sgn t) % 2 = 0) :
    CutBound t P w (L + sgn t) (3*a) := by
  obtain ⟨hf, ht⟩ := outer_ports h hv hb
  have hp := even_white_ports t P w he
  have hc := split_color P w (L + sgn t)
  have hi := split_arrivals t P w (L + sgn t)
  have ho := split_departures t P w (L + sgn t)
  have hb' := black_le_white h hv (L + sgn t)
  unfold CutBound
  omega

theorem odd_step {t : Bool} {L : Int} {a : Nat}
    (h : ConsistentWord P w) (hm : 0 < m) (hd : wordDrift P w = diagDrift m)
    (hb : CutBound t P w L a) (he : (L + sgn t) % 2 = 1) :
    CutBound t P w (L + sgn t) (3*a + m - 4*counted P (bounce t w (L + sgn t))) := by
  have hv : layer (wordDrift P w) = 0 := by rw [hd, layer_diagDrift]
  obtain ⟨hf, ht⟩ := outer_ports h hv hb
  have hp := odd_black_ports t P w he
  have hc := split_color P w (L + sgn t)
  have hi := split_arrivals t P w (L + sgn t)
  have ho := split_departures t P w (L + sgn t)
  have hw := white_le_black_add_m h hm hd (L + sgn t)
  unfold CutBound
  omega

theorem first_inner (t : Bool) (h : ConsistentWord P w)
    (hv : layer (wordDrift P w) = 0) :
    CutBound t P w (wall t P w + sgn t) (3 * counted P (onLayer w (wall t P w))) := by
  have hw := wall_odd t h hv
  apply even_step h hv (wall_bound t P w)
  cases t <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte] at * <;> omega

/-- The new wall-sensitive bound. The disjoint square reserves save four
units of the generic flow bound for every visit to this extreme. -/
theorem second_inner (t : Bool) (h : ConsistentWord P w)
    (hm : 0 < m) (hd : wordDrift P w = diagDrift m) :
    CutBound t P w (wall t P w + 2 * sgn t) (5 * counted P (onLayer w (wall t P w)) + m) := by
  have hv : layer (wordDrift P w) = 0 := by rw [hd, layer_diagDrift]
  have hw := wall_odd t h hv
  have hl : wall t P w + sgn t + sgn t = wall t P w + 2 * sgn t := by omega
  have hh := odd_step h hm hd (first_inner t h hv) (by omega)
  rw [hl] at hh
  have hcount := wall_le_bounces t h hv
  exact hh.weaken (by omega)

/-- Edge envelope from either wall: `1, 3, 6, 18, 55, 165, 496, …`. -/
def flowCoeff : Nat → Nat
  | 0 => 1
  | 1 => 3
  | 2 => 6
  | n+3 => 3 * flowCoeff (n+2) + (if (n+3)%2 = 0 then 1 else 0)

theorem flow_bound (t : Bool) (h : ConsistentWord P w)
    (hm : 0 < m) (hd : wordDrift P w = diagDrift m) (k : Nat) :
    CutBound t P w (wall t P w + (k : Int) * sgn t) (flowCoeff k * m) := by
  have hv : layer (wordDrift P w) = 0 := by rw [hd, layer_diagDrift]
  have hw := wall_odd t h hv
  have hw' := wall_le_m t h hm hd
  induction k with
  | zero =>
    simpa [flowCoeff] using (wall_bound t P w).weaken hw'
  | succ k ih =>
    match k with
    | 0 =>
      simpa [flowCoeff] using (first_inner t h hv).weaken (Nat.mul_le_mul_left 3 hw')
    | 1 =>
      have hs := (second_inner t h hm hd).weaken (show 5*counted P (onLayer w (wall t P w)) + m ≤ 6*m by omega)
      simpa [flowCoeff] using hs
    | n+2 =>
      have hs : sgn t = 1 ∨ sgn t = -1 := by cases t <;> decide
      have hpos : wall t P w + ((n+3 : Nat) : Int) * sgn t =
          wall t P w + ((n+2 : Nat) : Int) * sgn t + sgn t := by
        rcases hs with e | e <;> rw [e] <;> omega
      rw [hpos, flowCoeff, Nat.add_mul, Nat.mul_assoc]
      split
      · rename_i hk
        have he : (wall t P w + ((n+2 : Nat) : Int) * sgn t + sgn t) % 2 = 1 := by
          rcases hs with e | e <;> rw [e] <;> omega
        exact (odd_step h hm hd ih he).weaken (by omega)
      · rename_i hk
        have he : (wall t P w + ((n+2 : Nat) : Int) * sgn t + sgn t) % 2 = 0 := by
          rcases hs with e | e <;> rw [e] <;> omega
        exact (even_step h hv ih he).weaken (by omega)

theorem le_tot {f : Nat → Nat} (hi : i < P) : f i ≤ tot P f := by
  induction P with
  | zero => omega
  | succ p ih =>
    rw [tot_succ]
    by_cases he : i = p
    · subst i; omega
    · have := ih (by omega)
      omega

theorem tot_swap (P s : Nat) (f : Nat → Nat → Nat) :
    tot P (fun i => tot s (f i)) = tot s (fun j => tot P (fun i => f i j)) := by
  induction P with
  | zero =>
    change 0 = tot s (fun _ => 0)
    rw [tot_const, Nat.mul_zero]
  | succ p ih =>
    rw [tot_succ, ih, tot_add]
    apply tot_eq
    intro j _
    exact (tot_succ p (fun i => f i j)).symm

def east (w : Nat → Bool) (i : Nat) : Bool :=
  decide (outDir w i = Direction.east)

theorem east_prefix (w : Nat → Bool) (n : Nat) :
    4 * (counted n (east w) : Int) =
      (n : Int) + 2 * (wordPos w n).1 + (hit (inDir w n).horizontal : Int) := by
  rw [counted_tot]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tot_succ, show wordPos w (n+1) = move (wordPos w n) (outDir w n) by rfl,
      show inDir w (n+1) = outDir w n by rfl]
    unfold east outDir at *
    cases hd : inDir w n <;> cases w n <;> rw [hd] at ih <;>
      simp [turn, Direction.left, Direction.right, Direction.horizontal, hit, move] at ih ⊢ <;> omega

theorem east_period (h : ConsistentWord P w) (hd : wordDrift P w = diagDrift m) :
    4 * counted P (east w) = P + 2*m := by
  have ht := east_prefix w P
  rw [show inDir w P = .north from h.1, show wordPos w P = diagDrift m from hd] at ht
  simp [diagDrift, hit, Direction.horizontal] at ht
  omega

/-- An east move originates from an even layer, hence an odd index
counting up from the (odd) bottom. -/
theorem east_even (he : east w i = true) : layer (wordPos w i) % 2 = 0 := by
  have ha := inDir_horizontal_eq w i
  have he' : outDir w i = .east := of_decide_eq_true he
  unfold outDir at he'
  cases hd : inDir w i <;> cases hw : w i <;> rw [hd, hw] at he' <;>
    first | contradiction | rw [hd] at ha
  all_goals
    simp [Direction.horizontal] at ha
    omega

/-- The two-sided envelope at cut j, taking into account the direction
of the horizontal moves. -/
def eastCoeff (s j : Nat) : Nat :=
  if j % 2 = 1 then min (flowCoeff j) (flowCoeff (s - 1 - j)) else 0

def eastAt (w : Nat → Bool) (L : Int) (i : Nat) : Bool :=
  onLayer w L i && east w i

theorem eastAt_bound (h : ConsistentWord P w)
    (hm : 0 < m) (hd : wordDrift P w = diagDrift m)
    {s : Nat} (hs : topLayer P w - botLayer P w = s) (hj : j < s) :
    counted P (eastAt w (botLayer P w + j)) ≤ m * eastCoeff s j := by
  have hv : layer (wordDrift P w) = 0 := by rw [hd, layer_diagDrift]
  let L := botLayer P w + (j : Int)
  rw [eastCoeff]
  split
  · have hu : counted P (eastAt w L) ≤ counted P (leave 1 w L) := by
      rw [counted_tot, counted_tot]
      apply tot_le
      intro i _
      cases he : east w i
      · simp [eastAt, he, hit]
      · have hd' : outDir w i = .east := of_decide_eq_true he
        simp [eastAt, leave, he, hd', layerDelta]
    have hlo := (flow_bound false h hm hd j).2
    have hhi := (flow_bound true h hm hd (s-1-j)).1
    simp [sgn, wall] at hlo hhi
    rw [show topLayer P w + -((s-1-j : Nat) : Int) = L + 1 by dsimp [L]; omega] at hhi
    refine Nat.le_trans hu ?_
    rw [Nat.mul_comm]
    cases Nat.le_total (flowCoeff j) (flowCoeff (s - 1 - j)) with
    | inl hle => rw [Nat.min_eq_left hle]; exact hlo
    | inr hle => rw [Nat.min_eq_right hle]; exact Nat.le_trans (leave_next h hv 1 L) hhi
  · rename_i hn
    have hbot : botLayer P w % 2 = 1 := wall_odd false h hv
    rw [Nat.mul_zero, counted_tot]
    have heq : tot P (fun i => hit (eastAt w (botLayer P w + j) i)) = tot P (fun _ => 0) := by
      apply tot_eq
      intro i _
      cases he : east w i
      · simp [eastAt, he, hit]
      · have hev := east_even he
        have hne : layer (wordPos w i) ≠ botLayer P w + j := by omega
        simp [eastAt, onLayer, hne, hit]
    rw [heq, tot_const, Nat.mul_zero]; exact Nat.zero_le _

theorem east_sum_bound (h : ConsistentWord P w)
    (hm : 0 < m) (hd : wordDrift P w = diagDrift m)
    {s : Nat} (hs : topLayer P w - botLayer P w = s) :
    counted P (east w) ≤ m * tot s (eastCoeff s) := by
  have hv : layer (wordDrift P w) = 0 := by rw [hd, layer_diagDrift]
  let f := fun i (j : Nat) => hit (eastAt w (botLayer P w + j) i)
  rw [counted_tot, tot_mul]
  refine Nat.le_trans (m := tot P (fun i => tot s (f i))) ?_ ?_
  · apply tot_le
    intro i hi
    cases he : east w i
    · exact Nat.zero_le _
    · have ha := east_even he
      have ht : topLayer P w % 2 = 1 := wall_odd true h hv
      have hlo := botLayer_le_layer (w := w) hi
      have hhi := layer_le_topLayer (w := w) hi
      let j := (layer (wordPos w i) - botLayer P w).toNat
      have hj : j < s := by dsimp [j]; omega
      have hl : layer (wordPos w i) = botLayer P w + j := by dsimp [j]; omega
      have heq : hit true = f i j := by simp [f, eastAt, onLayer, hl, he]
      rw [heq]
      exact le_tot hj
  · rw [tot_swap]
    apply tot_le
    intro j hj
    have hb := eastAt_bound h hm hd hs hj
    rw [counted_tot] at hb
    exact hb

/-- A fixed-span period cap for *all* positive diagonal multiples. -/
theorem period_cap (h : ConsistentWord P w)
    (hm : 0 < m) (hd : wordDrift P w = diagDrift m)
    {s : Nat} (hs : topLayer P w - botLayer P w = s) :
    P + 2*m ≤ 4 * (m * tot s (eastCoeff s)) :=
  (east_period h hd).symm ▸ Nat.mul_le_mul_left 4 (east_sum_bound h hm hd hs)

theorem span_six_cap (h : ConsistentWord P w)
    (hm : 0 < m) (hd : wordDrift P w = diagDrift m)
    (hs : topLayer P w - botLayer P w = 6) : P ≤ 38*m := by
  have hb := period_cap (s := 6) h hm hd hs
  rw [show tot 6 (eastCoeff 6) = 10 by decide +kernel] at hb
  omega

theorem span_eight_cap (h : ConsistentWord P w)
    (hm : 0 < m) (hd : wordDrift P w = diagDrift m)
    (hs : topLayer P w - botLayer P w = 8) : P ≤ 110*m := by
  have hb := period_cap (s := 8) h hm hd hs
  rw [show tot 8 (eastCoeff 8) = 28 by decide +kernel] at hb
  omega

theorem span_ten_cap (h : ConsistentWord P w)
    (hm : 0 < m) (hd : wordDrift P w = diagDrift m)
    (hs : topLayer P w - botLayer P w = 10) : P ≤ 330*m := by
  have hb := period_cap (s := 10) h hm hd hs
  rw [show tot 10 (eastCoeff 10) = 83 by decide +kernel] at hb
  omega

theorem stdHighwaySE_witness :
    ConsistentWord 104 stdHighwaySE ∧ wordDrift 104 stdHighwaySE = diagDrift 2 ∧
    topLayer 104 stdHighwaySE - botLayer 104 stdHighwaySE = 10 ∧
    (∀ t, 2 ≤ counted 104 (bounce t stdHighwaySE (wall t 104 stdHighwaySE + 2 * sgn t))) ∧
    104 ≤ 330*2 := by
  have hs : topLayer 104 stdHighwaySE - botLayer 104 stdHighwaySE = 10 := by
    rw [stdHighwaySE_topLayer, stdHighwaySE_botLayer]
    decide
  have hd : wordDrift 104 stdHighwaySE = diagDrift 2 := stdHighwaySE_drift
  refine ⟨stdHighwaySE_consistent, hd, hs, ?_,
    span_ten_cap stdHighwaySE_consistent (by decide : 0 < 2) hd hs⟩
  intro t
  have hv : layer (wordDrift 104 stdHighwaySE) = 0 := by rw [hd, layer_diagDrift]
  apply Nat.le_trans _ (wall_le_bounces t stdHighwaySE_consistent hv)
  cases t
  · change 2 ≤ (layerPhases 104 stdHighwaySE (botLayer 104 stdHighwaySE)).length
    rw [stdHighwaySE_botLayer, stdHighwaySE_botPhases]
    decide
  · change 2 ≤ (layerPhases 104 stdHighwaySE (topLayer 104 stdHighwaySE)).length
    rw [stdHighwaySE_topLayer, stdHighwaySE_topPhases]
    decide

end LangtonsAnt.S120
