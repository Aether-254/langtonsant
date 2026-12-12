import DiagonalMultipleLanes

/-!
# Forced edge squares

Every extreme-layer visit of a consistent word of nonzero layer-zero drift
lies at the middle of a four-step first return. The endpoints are consecutive
in stable rank, so one is a white bounce two layers in. Distinct visits to a
fixed extreme force distinct white bounces, even across the period seam.
No occupancy or primitivity hypothesis is used.
-/

namespace LangtonsAnt.S120
open DiagonalMultipleLanes TwoCellDiagonal

-- true = top boundary, false = bottom. All directions are given in the
-- original (not rotated or translated) coordinates.
def wall (t : Bool) (P : Nat) (w : Nat → Bool) : Int :=
  if t then topLayer P w else botLayer P w

def sgn (t : Bool) : Int := if t then -1 else 1
def hOut (t : Bool) : Direction := if t then .east else .west
def vIn  (t : Bool) : Direction := if t then .south else .north
def hIn  (t : Bool) : Direction := if t then .west else .east
def vOut (t : Bool) : Direction := if t then .north else .south

variable {P i j : Nat} {w : Nat → Bool}

theorem wall_odd (t : Bool) (h : ConsistentWord P w)
    (hv : layer (wordDrift P w) = 0) : wall t P w % 2 = 1 := by
  cases t
  · exact botLayer_odd_of_layer_zero h hv
  · exact topLayer_odd_of_layer_zero h hv

theorem wall_spec (t : Bool) (h : ConsistentWord P w)
    (hv : layer (wordDrift P w) = 0) (hi : i < P)
    (hl : layer (wordPos w i) = wall t P w) :
    inDir w i = hOut t ∧ outDir w i = vIn t ∧
    ∀ j, j < P → Drift.SameClass (wordDrift P w) (wordPos w j) (wordPos w i) → j = i := by
  cases t
  · have hh := botLayer_phase_rigid_of_layer_zero h hv hi hl
    exact ⟨hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.2.2.1⟩
  · have hh := topLayer_phase_rigid_of_layer_zero h hv hi hl
    exact ⟨hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.2.2.1⟩

theorem forward_class (hi : i < P) {d : Direction} (he : outDir w i = d) :
    Drift.SameClass (wordDrift P w) (wordPos w (nextPhase P i)) (move (wordPos w i) d) := by
  subst d
  exact Drift.successor_class rfl hi

theorem backward_class (h : ConsistentWord P w) (hi : i < P) {d : Direction}
    (he : inDir w i = d) :
    Drift.SameClass (wordDrift P w) (wordPos w i) (move (wordPos w (prevPhase P i)) d) := by
  have hs := forward_class (prevPhase_lt hi) ((outDir_prevPhase h.1 hi).trans he)
  rwa [nextPhase_prevPhase hi] at hs

/-- A visit coming from the wall cannot also go to the wall. Otherwise
the unique adjacent extreme visits monopolize *both* the incoming and the
outgoing wall ports, leaving no turn for the rank-zero white visit. -/
theorem no_double_wall (t : Bool) (h : ConsistentWord P w)
    (hv : layer (wordDrift P w) = 0) (hi : i < P)
    (hl : layer (wordPos w i) = wall t P w + sgn t)
    (hin : inDir w i = vIn t) (hout : outDir w i = hOut t) : False := by
  have hcol : w i = true := by
    cases hc : w i
    · have hh := hout
      rw [outDir, hin, hc] at hh
      cases t <;> contradiction
    · rfl
  have hprev : layer (wordPos w (prevPhase P i)) = wall t P w := by
    have hs := layer_wordPos_prevPhase_of_layer_zero h.1 hv hi
    rw [hin, show layerDelta (vIn t) = sgn t by cases t <;> rfl] at hs
    omega
  have hnext : layer (wordPos w (nextPhase P i)) = wall t P w := by
    rw [layer_wordPos_nextPhase_of_layer_zero hv hi, hout, hl,
        show layerDelta (hOut t) = -sgn t by cases t <;> rfl]
    omega
  let c := wordPos w i
  let v := wordDrift P w
  have him : i ∈ Drift.classPhases v P w c :=
    Drift.mem_classPhases.mpr ⟨hi, Drift.SameClass.refl _ _⟩
  obtain ⟨j, hjm, hr⟩ := Drift.stableRank_surjective_on_class rfl h.2.1 (List.length_pos_of_mem him)
  obtain ⟨hj, hji⟩ := Drift.mem_classPhases.mp hjm
  have hjw : w j = false := by
    rw [Drift.consistentWord_stableRank_color h hj, hr]; rfl
  have hax := same_layer_same_axis w (layer_eq_of_sameClass hv hji)
  rw [hin] at hax
  have hor : inDir w j = vIn t ∨ outDir w j = hOut t := by
    rw [outDir, hjw]
    cases t <;> cases hjd : inDir w j <;>
      simp [hjd, vIn, hOut, Direction.horizontal, turn, Direction.right] at hax ⊢
  have heq : j = i := by
    rcases hor with hfrom | hto
    · have hpc := (Drift.sameClass_move_iff _ _ _ (vIn t)).mp
        (((backward_class h hj hfrom).symm.trans hji).trans (backward_class h hi hin))
      have ep := (wall_spec t h hv (prevPhase_lt hi) hprev).2.2 _ (prevPhase_lt hj) hpc
      have e := congrArg (nextPhase P) ep
      rwa [nextPhase_prevPhase hj, nextPhase_prevPhase hi] at e
    · have hnc := ((forward_class hj hto).trans
        ((Drift.sameClass_move_iff _ _ _ (hOut t)).mpr hji)).trans (forward_class hi hout).symm
      have en := (wall_spec t h hv (nextPhase_lt h.pos_period) hnext).2.2 _
        (nextPhase_lt h.pos_period) hnc
      exact UnitDiagonalMatching.succ_injective hj hi en
  rw [heq, hcol] at hjw
  contradiction

theorem south_square (p : Point) :
    UnitDiagonal.FirstReturn p [.south, .west, .north, .east] := by
  rw [UnitDiagonal.firstReturn_iff]
  obtain ⟨x, y⟩ := p
  refine ⟨by simp [UnitDiagonal.walk, move], ?_⟩
  intro k h0 hk
  have hk4 : k < 4 := hk
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl <;>
    simp [UnitDiagonal.walk, move, Prod.ext_iff] <;> omega

theorem return_square (t : Bool) (p : Point) :
    UnitDiagonal.FirstReturn p [vOut t, hOut t, vIn t, hIn t] := by
  cases t
  · exact south_square p
  · exact UnitDiagonal.firstReturn_NESW p

/-- The four-step first return covers exactly two steps on either side
of the extreme, not measured from an arbitrarily chosen period seam. -/
theorem wall_square (t : Bool) (h : ConsistentWord P w)
    (hv : layer (wordDrift P w) = 0) (hi : i < P)
    (hl : layer (wordPos w i) = wall t P w) :
    let a := prevPhase P (prevPhase P i)
    let b := nextPhase P (nextPhase P i)
    outDir w a = vOut t ∧ outDir w (prevPhase P i) = hOut t ∧
    outDir w i = vIn t ∧ outDir w (nextPhase P i) = hIn t ∧
    Drift.stableRank P w b = Drift.stableRank P w a + 1 := by
  obtain ⟨hin, ho, _⟩ := wall_spec t h hv hi hl
  have hp : outDir w (prevPhase P i) = hOut t := (outDir_prevPhase h.1 hi).trans hin
  have hn : inDir w (nextPhase P i) = vIn t := (inDir_nextPhase h.1 hi).trans ho
  have hlp : layer (wordPos w (prevPhase P i)) = wall t P w + sgn t := by
    have hs := layer_wordPos_prevPhase_of_layer_zero h.1 hv hi
    rw [hin, show layerDelta (hOut t) = -sgn t by cases t <;> rfl] at hs
    omega
  have hln : layer (wordPos w (nextPhase P i)) = wall t P w + sgn t := by
    rw [layer_wordPos_nextPhase_of_layer_zero hv hi, ho, hl]
    cases t <;> rfl
  have h0 : outDir w (prevPhase P (prevPhase P i)) = vOut t := by
    rw [outDir_prevPhase h.1 (prevPhase_lt hi)]
    have hx : inDir w (prevPhase P i) ≠ vIn t :=
      fun hx => no_double_wall t h hv (prevPhase_lt hi) hlp hx hp
    rw [outDir] at hp
    cases t <;> cases hd : inDir w (prevPhase P i) <;> cases hc : w (prevPhase P i) <;>
      simp [hd, hc, hOut, vIn, vOut, turn, Direction.left, Direction.right] at hp hx ⊢
  have h3 : outDir w (nextPhase P i) = hIn t := by
    have hx : outDir w (nextPhase P i) ≠ hOut t :=
      fun hx => no_double_wall t h hv (nextPhase_lt h.pos_period) hln hn hx
    rw [outDir, hn] at hx ⊢
    cases t <;> cases hc : w (nextPhase P i) <;>
      simp [hc, hIn, hOut, vIn, turn, Direction.left, Direction.right] at hx ⊢
  exact ⟨h0, hp, ho, h3, four_step_return_rank rfl h.2.1 (prevPhase_lt (prevPhase_lt hi))
    (nextPhase_prevPhase (prevPhase_lt hi)) (nextPhase_prevPhase hi) rfl rfl
    _ _ _ _ h0 hp ho h3 (return_square t)⟩

end LangtonsAnt.S120

namespace LangtonsAnt.S120
open DiagonalMultipleLanes TwoCellDiagonal

variable {P i j m : Nat} {w : Nat → Bool}

def counted (P : Nat) (f : Nat → Bool) : Nat :=
  ((List.range P).filter f).length

def onLayer (w : Nat → Bool) (L : Int) (i : Nat) : Bool :=
  decide (layer (wordPos w i) = L)

def colored (w : Nat → Bool) (L : Int) (b : Bool) (i : Nat) : Bool :=
  onLayer w L i && decide (w i = b)

def bounce (t : Bool) (w : Nat → Bool) (L : Int) (i : Nat) : Bool :=
  colored w L false i && decide (outDir w i = vOut t)

def squareWhite (P : Nat) (w : Nat → Bool) (i : Nat) : Nat :=
  if w (prevPhase P (prevPhase P i)) then nextPhase P (nextPhase P i)
  else prevPhase P (prevPhase P i)

def squareCorner (t : Bool) (p : Point) : Point :=
  move (move p (vIn t)) (hIn t)

theorem twoSteps {k : Nat} {d e : Direction}
    (hi : i < P) (hj : j < P) (hij : nextPhase P i = j) (hjk : nextPhase P j = k)
    (hd : outDir w i = d) (he : outDir w j = e) :
    Drift.SameClass (wordDrift P w) (wordPos w k) (move (move (wordPos w i) d) e) := by
  have h1 := forward_class hi hd
  have h2 := forward_class hj he
  rw [hij] at h1
  rw [hjk] at h2
  exact h2.trans ((Drift.sameClass_move_iff _ _ _ _).mpr h1)

theorem squareWhite_spec (t : Bool) (h : ConsistentWord P w)
    (hv : layer (wordDrift P w) = 0) (hi : i < P) (hl : layer (wordPos w i) = wall t P w) :
    let u := squareWhite P w i
    u < P ∧ bounce t w (wall t P w + 2 * sgn t) u = true ∧
      Drift.SameClass (wordDrift P w) (wordPos w u) (squareCorner t (wordPos w i)) := by
  obtain ⟨ha, hp, hi', hn, hr⟩ := wall_square t h hv hi hl
  have hap := prevPhase_lt (prevPhase_lt hi)
  have hbp : nextPhase P (nextPhase P i) < P := nextPhase_lt h.pos_period
  have hlc : layer (squareCorner t (wordPos w i)) = wall t P w + 2 * sgn t := by
    rw [squareCorner, layer_move, layer_move, hl,
        show layerDelta (vIn t) = sgn t by cases t <;> rfl,
        show layerDelta (hIn t) = sgn t by cases t <;> rfl]
    omega
  dsimp only [squareWhite]
  split
  · rename_i hblack
    have hc := twoSteps hi (nextPhase_lt h.pos_period) rfl rfl hi' hn
    have hlt := (layer_eq_of_sameClass hv hc).trans hlc
    have hw : w (nextPhase P (nextPhase P i)) = false := by
      rw [Drift.consistentWord_stableRank_color h hap, decide_eq_true_eq] at hblack
      rw [Drift.consistentWord_stableRank_color h hbp, hr, decide_eq_false_iff_not]
      omega
    have hdir : outDir w (nextPhase P (nextPhase P i)) = vOut t := by
      rw [outDir, hw, inDir_nextPhase h.1 (nextPhase_lt h.pos_period), hn]
      cases t <;> rfl
    exact ⟨hbp, by simp [bounce, colored, onLayer, hlt, hw, hdir], hc⟩
  · rename_i hnblack
    have hw := Bool.eq_false_iff.mpr hnblack
    have hs := (twoSteps hap (prevPhase_lt hi) (nextPhase_prevPhase (prevPhase_lt hi))
      (nextPhase_prevPhase hi) ha hp).symm
    have hc := (Drift.sameClass_move_iff _ _ _ (hIn t)).mpr
      ((Drift.sameClass_move_iff _ _ _ (vIn t)).mpr hs)
    have hclose : ∀ p, move (move (move (move p (vOut t)) (hOut t)) (vIn t)) (hIn t) = p :=
      fun p => (return_square t p).1
    rw [hclose] at hc
    have hlt := (layer_eq_of_sameClass hv hc).trans hlc
    exact ⟨hap, by simp [bounce, colored, onLayer, hlt, hw, ha], hc⟩

theorem image_bound {q : Nat → Bool} {ys : List Nat} (f : Nat → Nat)
    (hin : ∀ i, i < P → q i → f i ∈ ys)
    (hinj : ∀ i, i < P → q i → ∀ j, j < P → q j → f i = f j → i = j) :
    counted P q ≤ ys.length := by
  let xs := (List.range P).filter q
  have im : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y := by
    intro x hx y hy
    obtain ⟨h1,h2⟩ := List.mem_filter.mp hx
    obtain ⟨h3,h4⟩ := List.mem_filter.mp hy
    exact hinj x (List.mem_range.mp h1) h2 y (List.mem_range.mp h3) h4
  have mapnd : ∀ (l : List Nat), l.Nodup →
      (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro hd hm
      rw [List.nodup_cons] at hd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hd.2 (fun y hy z hz => hm y (by simp [hy]) z (by simp [hz]))⟩
      intro hmem
      obtain ⟨y,hy,he⟩ := List.mem_map.mp hmem
      have hxy := hm y (by simp [hy]) x (by simp) he
      exact hd.1 (hxy ▸ hy)
  have hnd := mapnd xs (List.nodup_range.filter _) im
  have hsub : xs.map f ⊆ ys := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨h1,h2⟩ := List.mem_filter.mp hi
    exact hin i (List.mem_range.mp h1) h2
  simpa only [List.length_map, counted, xs] using hnd.length_le_of_subset hsub

/-- A white same-side bounce is reserved for each occupied extreme lane.
This is stronger than the generic two-port bound that simply counts stubs. -/
theorem wall_le_bounces (t : Bool) (h : ConsistentWord P w)
    (hv : layer (wordDrift P w) = 0) :
    counted P (onLayer w (wall t P w)) ≤
      counted P (bounce t w (wall t P w + 2 * sgn t)) := by
  apply image_bound (squareWhite P w)
  · intro i hi hq
    obtain ⟨hu, hb, _⟩ := squareWhite_spec t h hv hi (of_decide_eq_true hq)
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hu, hb⟩
  · intro i hi hqi j hj hqj heq
    have hci := (squareWhite_spec t h hv hi (of_decide_eq_true hqi)).2.2
    have hcj := (squareWhite_spec t h hv hj (of_decide_eq_true hqj)).2.2
    rw [heq] at hci
    have hp := (Drift.sameClass_move_iff _ _ _ (vIn t)).mp
      ((Drift.sameClass_move_iff _ _ _ (hIn t)).mp (hci.symm.trans hcj))
    exact (wall_spec t h hv hj (of_decide_eq_true hqj)).2.2 _ hi hp

end LangtonsAnt.S120
