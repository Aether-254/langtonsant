import PersistA.MergedInterlacing

/-!
# Finite board-free scan of merged interlacing

For a drift (-2, 2) word, any two occupied sites on a merged ray are at
distance at most floor(P/4)+1.  The two coordinates are *local* to their
blocks; the proof accounts for the change of origin at the cut and for the
drift across the period seam.  Thus the nearest-occupied test can be made
finite without assuming a bound on gaps, hull convexity, or consistency.

The checker reconstructs the initial colour at a support point from the
first read of the block. It checks within-block visit alternation as well as
nearest-neighbour compatibility, so it does not require legal boards as inputs.
-/

namespace LangtonsAnt.PersistA.MergedInterlacing

open SharedBoundary GateRebase

def blocks (w : Nat → Bool) (P cut : Nat) : Bool → Block :=
  both (U w cut) (Northwest.V w P cut)

def skew (w : Nat → Bool) (i : Nat) : Int :=
  (wordPos w i).1 - (wordPos w i).2

def localSkew (x : Site) : Int := x.2.1 - x.2.2

theorem skew_step_bounds (w : Nat → Bool) (i : Nat) :
    skew w i - 1 ≤ skew w (i+1) ∧ skew w (i+1) ≤ skew w i + 1 := by
  simp only [skew, wordPos, wordTrace]
  cases turn (w i) (wordTrace w i).2 <;> simp only [move] <;> omega

theorem skew_bounds (w : Nat → Bool) {i j : Nat} (h : i ≤ j) :
    skew w i - (j : Int) + i ≤ skew w j ∧
    skew w j ≤ skew w i + (j : Int) - i := by
  induction h with
  | refl => omega
  | @step j _ ih =>
    have := skew_step_bounds w j
    simp only [Nat.succ_eq_add_one]
    omega

theorem localSkew_walk (x : Site) (n : Nat) :
    localSkew (walk x n) = localSkew x - 2 * (n : Int) := by
  induction n generalizing x with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk, ih]
    simp only [localSkew, forward, Northwest.advance]
    omega

/-- Local coordinates in the second block differ by (+1,-1), hence +2 in skew. -/
theorem occupied_skew {w : Nat → Bool} {P cut : Nat} (hc : cut ≤ P) {x : Site}
    (h : 0 < mult (blocks w P cut) x) :
    ∃ i : Nat, i < P ∧
      localSkew x = skew w i + (if i < cut then 0 else 2) := by
  rcases x with ⟨side,p⟩
  cases side with
  | false =>
    obtain ⟨i,hi,rfl⟩ := ((U w cut).support_iff p).mpr h
    rw [U_length] at hi
    refine ⟨i,by omega,?_⟩
    simp [localSkew, skew, hi]
  | true =>
    obtain ⟨i,hi,rfl⟩ := ((Northwest.V w P cut).support_iff p).mpr h
    rw [Northwest.V_length] at hi
    refine ⟨cut+i,by omega,?_⟩
    simp only [localSkew, Northwest.V_pos, Northwest.advance, skew]
    split <;> omega

/-- The seam contributes four units of skew, not zero. This bound works at
any cut (including 0 and P), before imposing the word's colour constraints. -/
theorem merged_radius {w : Nat → Bool} {P cut n : Nat}
    (hd : wordDrift P w = (-2,2)) (hc : cut ≤ P) {x : Site}
    (hx : 0 < mult (blocks w P cut) x)
    (hy : 0 < mult (blocks w P cut) (walk x n)) :
    4 * n ≤ P + 4 := by
  obtain ⟨i,hi,hxi⟩ := occupied_skew hc hx
  obtain ⟨j,hj,hyj⟩ := occupied_skew hc hy
  have hxy := localSkew_walk x n
  have h0 : skew w 0 = 0 := rfl
  have hP : skew w P = -4 := by
    change (wordDrift P w).1 - (wordDrift P w).2 = -4
    rw [hd]
    decide
  by_cases hij : i ≤ j
  · have h1 := skew_bounds w (Nat.zero_le i)
    have h2 := skew_bounds w hij
    have h3 := skew_bounds w (Nat.le_of_lt hj)
    split at hxi <;> split at hyj <;> omega
  · have h1 := skew_bounds w (Nat.zero_le j)
    have h2 := skew_bounds w (Nat.le_of_not_ge hij)
    have h3 := skew_bounds w (Nat.le_of_lt hi)
    split at hxi <;> split at hyj <;> omega

/-- A nearest occupied neighbour supplies its *post*-block colour; no
neighbour in range supplies white. Unoccupied board bits are not consulted. -/
def scan (B : Bool → Block) (A : Bool → Board) : Site → Nat → Bool
  | _, 0 => false
  | x, n+1 =>
    if mult B (forward x) = 0 then scan B A (forward x) n
    else bit (mult B (forward x)) ^^ entry A (forward x)

theorem scan_last {B : Bool → Block} (A : Bool → Board) {x : Site} (h : Last B x)
    (fuel : Nat) : scan B A x fuel = false := by
  induction fuel generalizing x with
  | zero => rfl
  | succ n ih =>
    have he : mult B (forward x) = 0 := h 0
    rw [scan, ite_eq_left he]
    exact ih (fun j => h (j+1))

theorem scan_hit {B : Bool → Block} (A : Bool → Board) {x : Site} {n fuel : Nat}
    (h : 0 < mult B (walk x (n+1)))
    (he : ∀ j, j < n → mult B (walk x (j+1)) = 0)
    (hf : n < fuel) :
    scan B A x fuel =
      (bit (mult B (walk x (n+1))) ^^ entry A (walk x (n+1))) := by
  induction n generalizing x fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ f =>
      have hp : mult B (forward x) ≠ 0 := Nat.ne_of_gt h
      rw [scan, ite_eq_right hp]
      rfl
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have h0 : mult B (forward x) = 0 := he 0 (by omega)
      rw [scan, ite_eq_left h0]
      exact ih (x := forward x) h (fun j hj => he (j+1) (by omega)) (by omega)

theorem scan_next {w : Nat → Bool} {P cut : Nat} {x y : Site}
    (hd : wordDrift P w = (-2,2)) (hc : cut ≤ P) (A : Bool → Board)
    (hx : 0 < mult (blocks w P cut) x)
    (h : Next (blocks w P cut) x y) :
    scan (blocks w P cut) A x (P / 4 + 1) =
      (bit (mult (blocks w P cut) y) ^^ entry A y) := by
  obtain ⟨n,rfl,hp,he⟩ := h
  have hr := merged_radius hd hc hx hp
  exact scan_hit A hp he (by omega)

theorem localLaw_iff_scan {w : Nat → Bool} {P cut : Nat}
    (hd : wordDrift P w = (-2,2)) (hc : cut ≤ P) (A : Bool → Board) :
    LocalLaw (blocks w P cut) A ↔
      ∀ x, 0 < mult (blocks w P cut) x →
        entry A x = scan (blocks w P cut) A x (P / 4 + 1) := by
  constructor
  · intro h x hx
    rcases last_or_next (blocks w P cut) x with ht | ⟨y,hy⟩
    · rw [(h x hx).1 ht, scan_last A ht]
    · rw [(h x hx).2 y hy, scan_next hd hc A hx hy]
  · intro h x hx
    exact ⟨fun ht => (h x hx).trans (scan_last A ht _),
      fun _ hy => (h x hx).trans (scan_next hd hc A hx hy)⟩

/-- The default value at an unvisited point is immaterial. -/
def firstBoard (b : Block) (p : Point) : Bool :=
  match (List.range b.length).find? (fun i => decide (b.pos i = p)) with
  | some i => b.color i
  | none => false

theorem firstBoard_on_support {b : Block} {a : Board} (ha : b.Legal a)
    {p : Point} (hp : b.Support p) : firstBoard b p = a p := by
  unfold firstBoard
  cases hs : (List.range b.length).find? (fun i => decide (b.pos i = p)) with
  | none =>
    obtain ⟨j,hj,hpos⟩ := hp
    have h := List.find?_range_eq_none.mp hs j hj
    simp [hpos] at h
  | some i =>
    obtain ⟨he,hi,hfirst⟩ := List.find?_range_eq_some.mp hs
    have hip : b.pos i = p := of_decide_eq_true he
    have hv : b.visits i (b.pos i) = 0 := by
      rw [hip]
      apply List.countP_eq_zero.mpr
      intro j hj hjp
      have h := hfirst j (List.mem_range.mp hj)
      simp [hjp] at h
    simpa only [hip] using
      (Block.first_visit_color ha (List.mem_range.mp hi) hv).symm

theorem legal_firstBoard {b : Block} {a : Board} (ha : b.Legal a) :
    b.Legal (firstBoard b) :=
  (Block.legal_congr_on_support (fun _ hp => firstBoard_on_support ha hp)).mpr ha

def checkReads (b : Block) : Bool :=
  (List.range b.length).all fun i =>
    decide (b.color i = (firstBoard b (b.pos i) ^^ bit (b.visits i (b.pos i))))

theorem checkReads_iff (b : Block) : checkReads b = true ↔ b.Legal (firstBoard b) := by
  simp only [checkReads, List.all_eq_true, List.mem_range, decide_eq_true_eq, Block.Legal]

def checkSide (B : Bool → Block) (A : Bool → Board) (fuel : Nat) (side : Bool) : Bool :=
  (List.range (B side).length).all fun i =>
    let x := (side, (B side).pos i)
    decide (entry A x = scan B A x fuel)

theorem checkSide_iff (B : Bool → Block) (A : Bool → Board) (fuel : Nat) (side : Bool) :
    checkSide B A fuel side = true ↔
      ∀ p, 0 < mult B (side,p) → entry A (side,p) = scan B A (side,p) fuel := by
  simp only [checkSide, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h p hp
    obtain ⟨i,hi,rfl⟩ := ((B side).support_iff p).mpr hp
    exact h i hi
  · intro h i hi
    exact h _ (((B side).support_iff _).mp ⟨i,hi,rfl⟩)

theorem checkSides_iff {w : Nat → Bool} {P cut : Nat}
    (hd : wordDrift P w = (-2,2)) (hc : cut ≤ P) (A : Bool → Board) :
    (checkSide (blocks w P cut) A (P / 4 + 1) false &&
      checkSide (blocks w P cut) A (P / 4 + 1) true) = true ↔
        LocalLaw (blocks w P cut) A := by
  rw [Bool.and_eq_true, checkSide_iff, checkSide_iff, localLaw_iff_scan hd hc]
  constructor
  · rintro ⟨hU,hV⟩ ⟨s,p⟩ hp
    cases s
    · exact hU p hp
    · exact hV p hp
  · intro h
    exact ⟨fun p => h (false,p),fun p => h (true,p)⟩

/-- The boundary test takes only a finite word prefix and its cut.
Heading restoration, northwest drift and valid cut are separate geometry checks. -/
def checkMerged (w : Nat → Bool) (P cut : Nat) : Bool :=
  let b := blocks w P cut
  let a := both (firstBoard (b false)) (firstBoard (b true))
  checkReads (b false) && checkReads (b true) &&
    (checkSide b a (P / 4 + 1) false && checkSide b a (P / 4 + 1) true)

theorem checkMerged_iff {w : Nat → Bool} {P cut : Nat}
    (hdir : (wordTrace w P).2 = .north) (hd : wordDrift P w = (-2,2)) (hc : cut ≤ P) :
    checkMerged w P cut = true ↔ ConsistentWord P w := by
  let u := U w cut
  let v := Northwest.V w P cut
  change ((checkReads u && checkReads v) &&
    (checkSide (blocks w P cut) (both (firstBoard u) (firstBoard v)) (P / 4 + 1) false &&
     checkSide (blocks w P cut) (both (firstBoard u) (firstBoard v)) (P / 4 + 1) true)) = true ↔ _
  rw [Bool.and_eq_true, Bool.and_eq_true, checkReads_iff, checkReads_iff, checkSides_iff hd hc]
  constructor
  · rintro ⟨⟨hu,hv⟩,h⟩
    exact (consistentWord_iff_localLaw hdir hd hc hu hv).mpr h
  · intro hw
    obtain ⟨hu,hv⟩ := (Northwest.consistentWord_iff_initial_legal hdir hd hc).mp hw
    have hu' := legal_firstBoard hu
    have hv' := legal_firstBoard hv
    exact ⟨⟨hu',hv'⟩,(consistentWord_iff_localLaw hdir hd hc hu' hv').mp hw⟩

/-- Positive control at the real 10/94 gate split, via the certified 104-step word. -/
theorem stdHighwaySE_checkMerged :
    checkMerged (cyclicShift 104 TwoCellDiagonal.stdHighwaySE 16) 104 10 = true := by
  obtain ⟨hw,hd,_⟩ := stdHighwaySE_explicit_boundary
  exact (checkMerged_iff hw.1 hd (by decide : 10 ≤ 104)).mpr hw

end LangtonsAnt.PersistA.MergedInterlacing
