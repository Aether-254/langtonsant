import BoardTraceResidue

/-!
# Board differences bound the head displacement

The natural head coordinate is the midpoint of the incoming edge.
Doubling both coordinates makes every step a diagonal unit step.
Each stripe of the endpoint board difference pays for its own part
of the displacement, including a possible unit at either endpoint.
-/
namespace LangtonsAnt.BoardTrace

def middle (s : State) : Point :=
  (2*s.pos.1 - (move (0,0) s.dir).1, 2*s.pos.2 - (move (0,0) s.dir).2)

def remainder (m X : Int) : Int := max (m+1-2*X) 0

def clip (m X : Int) : Int := remainder m X - remainder m (X+1)

def fold4 (z : Int) : Int := min (z%4) (4-z%4)

theorem ray_fold_x (X : Int) (s : State) :
    fold4 (ray false X s) = clip (middle s).1 X := by
  have hz : checkerSign s.pos = 1 ∨ checkerSign s.pos = -1 :=
    checkerSign_eq_one_or_neg_one s.pos
  rcases Int.lt_trichotomy s.pos.1 X with h | h | h
  · have hne : s.pos.1 ≠ X := by omega
    cases hd : s.dir <;> simp [fold4,ray,headPot,stair,delta,h,hne,clip,remainder,
      middle,hd,move] <;> omega
  · cases hd : s.dir <;> rcases hz with hz | hz <;>
      simp [fold4,ray,headPot,stair,delta,h,hz,clip,remainder,middle,hd,move] <;> omega
  · have hne : s.pos.1 ≠ X := by omega
    have hlt : ¬ s.pos.1 < X := by omega
    cases hd : s.dir <;> rcases hz with hz | hz <;>
      simp [fold4,ray,headPot,stair,delta,hlt,hne,hz,clip,remainder,middle,hd,move] <;> omega

theorem ray_fold (b : Bool) (X : Int) (s : State) :
    fold4 (ray b X s) = clip (coord b (middle s)) X := by
  cases b
  · exact ray_fold_x X s
  · have hm : (middle (rotateState .east s)).1 = (middle s).2 := by
      cases hd : s.dir <;>
        simp [middle,rotateState,rotatePoint,rotateDir,hd,Direction.right,move]
    change fold4 (ray false X (rotateState .east s)) = clip (middle s).2 X
    rw [ray_fold_x,hm]

def tally (b : Bool) (X : Int) (xs : List Point) : Nat :=
  (xs.filter fun p => decide (coord b p = X)).length

theorem stripe_bound (b : Bool) (X : Int) (a c : Board) (xs : List Point) :
    (stripe b X a c xs).natAbs ≤ tally b X xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons p xs ih =>
    change (dye b X a c p + stripe b X a c xs).natAbs ≤ _
    by_cases he : coord b p = X
    · have hd : (dye b X a c p).natAbs ≤ 1 := by
        rcases checkerSign_eq_one_or_neg_one p with h | h <;>
          cases ha : a p <;> cases hc : c p <;> simp [dye,change,delta,he,h,ha,hc]
      have ht : tally b X (p::xs) = tally b X xs + 1 := by simp [tally,he]
      rw [ht]
      omega
    · simpa [dye,delta,he,tally] using ih

theorem fold_distance {u v k : Int} (h : (u-v+k)%4 = 0) :
    (fold4 u - fold4 v).natAbs ≤ k.natAbs := by
  unfold fold4
  omega

/-- Local form. A stripe strictly between the two head positions costs
at least two changed cells; endpoint stripes are counted as well. -/
theorem stripe_distance (b : Bool) (X : Int) (s : State) (n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : Covers s.board (run s n).board xs) :
    (clip (coord b (middle (run s n))) X - clip (coord b (middle s)) X).natAbs ≤
      tally b X xs := by
  rw [← ray_fold,← ray_fold]
  exact Nat.le_trans (fold_distance (stripe_run b X s n hd hc)) (stripe_bound ..)

def remaining (b : Bool) (X : Int) (xs : List Point) : Nat :=
  (xs.filter fun p => decide (X ≤ coord b p)).length

theorem remaining_cut (b : Bool) (X : Int) (xs : List Point) :
    remaining b X xs = tally b X xs + remaining b (X+1) xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    unfold remaining tally at *
    rcases Int.lt_trichotomy (coord b p) X with h | h | h
    · simp [show ¬ X ≤ coord b p by omega,show coord b p ≠ X by omega,
        show ¬ X+1 ≤ coord b p by omega,ih]
    · subst X
      have hh : ¬ coord b p + 1 ≤ coord b p := by omega
      simp [hh,ih]; omega
    · simp [show X ≤ coord b p by omega,show coord b p ≠ X by omega,
        show X+1 ≤ coord b p by omega,ih,Nat.add_assoc]

theorem telescope {b : Bool} {u v : Int} {xs : List Point}
    (h : ∀ X : Int, clip u X - clip v X ≤ tally b X xs) :
    u-v ≤ xs.length := by
  let hi := max 0 (max u v) + 1
  let lo := min 0 (min u v)
  have aux : ∀ k : Nat, remainder u (hi-k) - remainder v (hi-k) ≤ remaining b (hi-k) xs := by
    intro k
    induction k with
    | zero => dsimp [hi,remainder]; omega
    | succ k ih =>
      let X := hi-↑(k+1)
      have ha : hi-k = X+1 := by dsimp [X]; omega
      rw [ha] at ih
      have hb := h X
      unfold clip at hb
      change remainder u X - remainder v X ≤ remaining b X xs
      rw [remaining_cut]
      omega
  have hh := aux (hi-lo).toNat
  rw [show hi - ↑(hi-lo).toNat = lo by dsimp [hi,lo]; omega] at hh
  have hle : remaining b lo xs ≤ xs.length := List.length_filter_le _ _
  unfold remainder at hh
  dsimp [lo] at hh hle
  omega

/-- Endpoint board Hamming distance bounds each coordinate of the
doubled incoming-edge midpoint displacement, with no additive error. -/
theorem midpoint_distance (b : Bool) (s : State) (n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : Covers s.board (run s n).board xs) :
    (coord b (middle (run s n)) - coord b (middle s)).natAbs ≤ xs.length := by
  have h := stripe_distance b
  have hu : coord b (middle (run s n)) - coord b (middle s) ≤ xs.length := by
    apply telescope (b:=b)
    intro X
    have := h X s n hd hc
    omega
  have hv : coord b (middle s) - coord b (middle (run s n)) ≤ xs.length := by
    apply telescope (b:=b)
    intro X
    have := h X s n hd hc
    omega
  omega

theorem midpoint_window (s : State) (m n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : Covers (run s m).board (run s (m+n)).board xs) :
    (middle (run s (m+n))).1 - (middle (run s m)).1 ≤ xs.length ∧
    (middle (run s m)).1 - (middle (run s (m+n))).1 ≤ xs.length ∧
    (middle (run s (m+n))).2 - (middle (run s m)).2 ≤ xs.length ∧
    (middle (run s m)).2 - (middle (run s (m+n))).2 ≤ xs.length := by
  rw [run_add] at hc ⊢
  have hx := midpoint_distance false _ _ hd hc
  have hy := midpoint_distance true _ _ hd hc
  simp only [coord,Bool.false_eq_true,↓reduceIte] at hx hy
  omega

end LangtonsAnt.BoardTrace

