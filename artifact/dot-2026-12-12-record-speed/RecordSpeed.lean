import RecordDeadline

/-!
An upper speed bound is proved first on an arbitrary white advancing
half-plane, then on every orbit from a finite-support board. It gives a
necessary condition on drift and period by taking arbitrarily many
translates. No eventual periodicity is assumed in the finite-time bound.
-/

namespace LangtonsAnt.RecordFront

def Launch (s : State) : Prop :=
  s.dir = .north ∧ (∀ p, weight s.pos ≤ weight p → s.board p = false) ∧
    s.board (s.pos.1, s.pos.2 - 1) = false

theorem no_visit (s : State) (p : Point) (t : Nat)
    (hu : ∀ i, i < t → (run s i).pos ≠ p) : (run s t).board p = s.board p := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hn := hu t (by omega)
    change flip (run s t).board (run s t).pos p = _
    rw [flip_other _ (Ne.symm hn)]
    exact ih (fun i hi => hu i (by omega))

/-- The time preceding a first arrival from two or more levels behind must
read black to leave north; otherwise the cell two steps ago was too high. -/
theorem black_before_north (a : State) (he : (step (step a)).dir = .north)
    (hl : weight a.pos < weight (step (step a)).pos) :
    (step a).board (step a).pos = true := by
  let b := step a
  have hd : turn (b.board b.pos) b.dir = .north := he
  have ha : b.pos = move a.pos b.dir := rfl
  have hb : (step b).pos = move b.pos (step b).dir := rfl
  change (step b).dir = .north at he
  rw [he] at hb
  change weight a.pos < weight (step b).pos at hl
  change b.board b.pos = true
  cases hc : b.board b.pos with
  | true => rfl
  | false =>
    rw [hc] at hd
    have hw : b.dir = .west := by revert hd; cases b.dir <;> decide
    rw [hw] at ha
    rw [hb, ha] at hl
    simp only [weight, move] at hl
    omega

theorem first_launch {s : State} {L : Int} {t : Nat}
    (h0 : weight s.pos + 2 ≤ L)
    (hw : ∀ p, L ≤ weight p → s.board p = false)
    (ha : L % 2 = axisParity s)
    (ht : L ≤ weight (run s t).pos)
    (hf : ∀ i, i < t → weight (run s i).pos < L) :
    weight (run s t).pos = L ∧ Launch (run s t) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k+1+1 := by
    have := weight_run s t
    exact ⟨t-2, by omega⟩
  have h1 := hf (k+1) (by omega)
  have h2 := hf k (by omega)
  have hle : weight (run s (k+1+1)).pos ≤ weight (run s (k+1)).pos + 1 :=
    weight_step (run s (k+1))
  have he : weight (run s (k+1+1)).pos = L := by omega
  have hdir : (run s (k+1+1)).dir = .north := by
    have hp := (axisParity_run s (k+1+1)).trans ha.symm
    unfold axisParity at hp
    rw [he] at hp
    have hmove : (run s (k+1+1)).pos =
        move (run s (k+1)).pos (run s (k+1+1)).dir := rfl
    rw [hmove] at ht
    cases hd : (run s (k+1+1)).dir <;> rw [hd] at hp ht <;>
      simp only [weight, move, Direction.horizontal, Bool.false_eq_true, ↓reduceIte] at h1 hp ht <;>
      first | rfl | omega
  refine ⟨he, hdir, ?_, ?_⟩
  · intro p hp
    have hu : ∀ i, i < k+1+1 → (run s i).pos ≠ p := by
      intro i hi hi'
      have := hf i hi
      rw [hi'] at this
      omega
    rw [no_visit _ _ _ hu]
    exact hw _ (by omega)
  · have hb : (run s (k+1)).board (run s (k+1)).pos = true :=
      black_before_north (run s k) hdir (by
        change weight (run s k).pos < weight (run s (k+1+1)).pos; omega)
    have hmove : (run s (k+1+1)).pos =
        move (run s (k+1)).pos (run s (k+1+1)).dir := rfl
    rw [hdir] at hmove
    have hpred : ((run s (k+1+1)).pos.1, (run s (k+1+1)).pos.2 - 1) =
        (run s (k+1)).pos := by
      rw [hmove]
      apply Prod.ext <;> simp [move]
    rw [hpred]
    change flip (run s (k+1)).board (run s (k+1)).pos (run s (k+1)).pos = false
    rw [flip_same, hb]; rfl

set_option exponentiation.threshold 1024 in
theorem launch_delay {s : State} {speed cap : Nat}
    (hc : Valid speed cap (2^494) 0) (hs : Launch s) :
    ∃ k, 1 ≤ k ∧ k ≤ cap ∧ ∀ n : Nat, weight s.pos + 2 * (k:Int) ≤
      weight (run s n).pos → speed*k ≤ n := by
  let b := translate (negPoint s.pos) s
  have ha : Agree b.board (2^494) 0 := by
    intro p hp hk
    rw [Nat.zero_testBit]
    change s.board (subPoint p (negPoint s.pos)) = false
    rcases hk with h | h
    · apply hs.2.1
      simp only [weight, subPoint, negPoint] at h ⊢
      omega
    · rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
      have hq : (0,-1) = p := slot_inj (by unfold Box; decide) hp (by
        rw [← h]; decide)
      subst p
      have he : subPoint (0,-1) (negPoint s.pos) = (s.pos.1, s.pos.2 - 1) := by
        apply Prod.ext <;> simp only [subPoint, negPoint] <;> omega
      rw [he]
      exact hs.2.2
  have hd := hc b.board ha
  have he : (⟨b.board, (0,0), .north⟩ : State) = b := by
    simp [b, translate, addPoint, negPoint, hs.1] <;> omega
  rw [he] at hd
  obtain ⟨k, hk, hu, hm⟩ := hd
  refine ⟨k, hk, hu, ?_⟩
  intro n hn
  have hi : 2 * (k:Int) ≤ weight (run b n).pos := by
    unfold b
    rw [translate_run]
    simp only [weight, translate, negPoint, addPoint] at hn ⊢
    omega
  have := hm n hi
  omega

/-- Restart only at pair boundaries certified by the previous launch.
The last unfinished block can account for at most 2*cap-1 levels. -/
theorem launch_speed {s : State} {a cap : Nat}
    (hc : Valid (2*a) cap (2^494) 0) (hs : Launch s) (n : Nat) :
    (a:Int) * (weight (run s n).pos - weight s.pos - (2*(cap:Int)-1)) ≤ n := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    obtain ⟨k, hk, hu, hd⟩ := launch_delay hc hs
    let L := weight s.pos + 2 * (k : Int)
    by_cases htop : L ≤ weight (run s n).pos
    · obtain ⟨t, ht, hmin⟩ := exists_least
        (p := fun i => L ≤ weight (run s i).pos) (n+1) n (by omega) htop
      have htn : t ≤ n := Nat.le_of_not_lt (fun h => hmin n h htop)
      have hdelay := hd t ht
      have hlevel : weight s.pos + 2 ≤ L := by unfold L; omega
      have hlt : 0 < t := by
        have := weight_run s t
        omega
      have hax : L % 2 = axisParity s := by
        simp only [L, axisParity, hs.1, Direction.horizontal, Bool.false_eq_true, ↓reduceIte]
        omega
      obtain ⟨he, he'⟩ := first_launch hlevel
        (fun p hp => hs.2.1 p (by omega)) hax ht
        (fun i hi => Int.lt_of_not_ge (hmin i hi))
      have hi := ih (n-t) (by omega) he'
      rw [← run_add, Nat.add_sub_of_le htn, he] at hi
      have hf : (a:Int) * (weight (run s n).pos - weight s.pos - (2*(cap:Int)-1)) =
          (a:Int) * (weight (run s n).pos - L - (2*(cap:Int)-1)) + ↑(2*a*k) := by
        have hsplit : weight (run s n).pos - weight s.pos - (2*(cap:Int)-1) =
            (weight (run s n).pos - L - (2*(cap:Int)-1)) + 2*k := by unfold L; omega
        rw [hsplit, Int.mul_add, ← Int.mul_assoc, Int.mul_comm (a:Int) 2]
        rw [Int.natCast_mul, Int.natCast_mul]; rfl
      rw [hf]
      omega
    · have hneg : weight (run s n).pos - weight s.pos - (2*(cap:Int)-1) ≤ 0 := by
        unfold L at htop
        omega
      exact Int.le_trans (Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hneg) (by omega)

/-- Ahead of the initial support the first correctly oriented record has a
launch. Merely retaining the first 2*cap+2 levels gives uniform startup. -/
theorem half_plane_speed {s : State} {a cap : Nat} {B : Int}
    (hc : Valid (2*a) cap (2^494) 0)
    (hp : weight s.pos ≤ B) (hw : ∀ p, B < weight p → s.board p = false)
    (n : Nat) :
    (a:Int) * (weight (run s n).pos - B - (2*(cap:Int)+2)) ≤ n := by
  let L := if (B+2) % 2 = axisParity s then B+2 else B+3
  have hL : B + 2 ≤ L ∧ L ≤ B + 3 ∧ L % 2 = axisParity s := by
    unfold L axisParity
    split <;> omega
  by_cases htop : L ≤ weight (run s n).pos
  · obtain ⟨t, ht, hmin⟩ := exists_least
      (p := fun i => L ≤ weight (run s i).pos) (n+1) n (by omega) htop
    have htn : t ≤ n := Nat.le_of_not_lt (fun h => hmin n h htop)
    obtain ⟨he, he'⟩ := first_launch (s := s) (L := L) (by omega)
      (fun p h => hw p (by omega)) hL.2.2 ht
      (fun i hi => Int.lt_of_not_ge (hmin i hi))
    have hi := launch_speed hc he' (n-t)
    rw [← run_add, Nat.add_sub_of_le htn, he] at hi
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega) (by omega))
      (Int.le_trans hi (by omega))
  · have hneg : weight (run s n).pos - B - (2*(cap:Int)+2) ≤ 0 := by omega
    exact Int.le_trans (Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hneg) (by omega)

theorem support_bound {s : State} (hf : FiniteSupport s.board) :
    ∃ B : Int, weight s.pos ≤ B ∧ ∀ p, B < weight p → s.board p = false := by
  obtain ⟨l, hl⟩ := hf
  have h : ∃ k : Int, ∀ p ∈ l, weight p ≤ k := by
    clear hl
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons q qs ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨max k (weight q), ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hm
      · omega
      · have := hk p hm; omega
  obtain ⟨k, hk⟩ := h
  refine ⟨max (weight s.pos) k, by omega, ?_⟩
  intro p hp
  cases hbp : s.board p with
  | false => rfl
  | true => have := hk p (hl p hbp); omega

theorem eventually_bounded_speed {s : State} {a cap : Nat}
    (hc : Valid (2*a) cap (2^494) 0)
    (hf : FiniteSupport s.board) :
    ∃ C : Int, ∀ n : Nat, (a:Int) * weight (run s n).pos ≤ (n:Int) + C := by
  obtain ⟨B, hp, hw⟩ := support_bound hf
  refine ⟨a*B + a*(2*(cap:Int)+2), ?_⟩
  intro n
  have h := half_plane_speed hc hp hw n
  rw [Int.mul_sub, Int.mul_sub] at h
  omega

/-- Four orientations of the preceding half-plane estimate bound the full
L¹ distance with a common additive constant, also on nonperiodic runs. -/
theorem finite_support_cone {s : State} {a cap : Nat}
    (hc : Valid (2*a) cap (2^494) 0) (hf : FiniteSupport s.board) :
    ∃ C : Int, ∀ n : Nat, (a:Int) * driftL1 (run s n).pos ≤ (n:Int) + C := by
  obtain ⟨A, hA⟩ := eventually_bounded_speed hc hf
  obtain ⟨B, hB⟩ := eventually_bounded_speed hc (finiteSupport_rotate hf .east)
  obtain ⟨C, hC⟩ := eventually_bounded_speed hc (finiteSupport_rotate hf .south)
  obtain ⟨D, hD⟩ := eventually_bounded_speed hc (finiteSupport_rotate hf .west)
  refine ⟨max (max A B) (max C D), ?_⟩
  intro n
  specialize hA n
  specialize hB n
  specialize hC n
  specialize hD n
  rw [rotate_run] at hB hC hD
  simp only [rotateState, rotatePoint, weight] at hA hB hC hD
  have he : (driftL1 (run s n).pos : Int) =
         (run s n).pos.1 + (run s n).pos.2 ∨
       (driftL1 (run s n).pos : Int) =
         (run s n).pos.2 + -(run s n).pos.1 ∨
       (driftL1 (run s n).pos : Int) =
         -(run s n).pos.1 + -(run s n).pos.2 ∨
       (driftL1 (run s n).pos : Int) =
         -(run s n).pos.2 + (run s n).pos.1 := by
    unfold driftL1
    omega
  rcases he with he | he | he | he <;> rw [he] <;> omega

theorem oriented_highway_speed {s : State} {T P a cap : Nat} {v : Point}
    (hc : Valid (2*a) cap (2^494) 0)
    (hf : FiniteSupport s.board) (hh : HighwayFrom s T P v) :
    (a:Int) * weight v ≤ P := by
  obtain ⟨C, hb⟩ := eventually_bounded_speed hc hf
  have ha (k : Nat) : weight (run s (T+k*P)).pos =
      weight (run s T).pos + (k:Int) * weight v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, (hh _ (by omega)).1]
      change weight (addPoint (run s (T+k*P)).pos v) = _
      rw [weight_addPoint, ih]
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
      omega
  apply Int.le_of_not_gt
  intro hgt
  let k := ((T:Int) + C - a * weight (run s T).pos).toNat + 1
  have hu := hb (T+k*P)
  rw [ha, Int.mul_add, ← Int.mul_assoc, Int.mul_comm (a:Int) (k:Int), Int.mul_assoc,
      show ((T+k*P : Nat):Int) = (T:Int)+(k:Int)*(P:Int) by simp only [Int.natCast_add, Int.natCast_mul]] at hu
  have hl : (k:Int) * ((P:Int)+1) ≤ (k:Int) * (a * weight v) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  rw [Int.mul_add, Int.mul_one] at hl
  have hk : (T:Int) + C - a * weight (run s T).pos < (k:Int) := by unfold k; omega
  omega

theorem highway_speed {s : State} {T P a cap : Nat} {v : Point}
    (hc : Valid (2*a) cap (2^494) 0)
    (hf : FiniteSupport s.board) (hh : HighwayFrom s T P v) :
    a * driftL1 v ≤ P := by
  have rot : ∃ d : Direction, weight (rotatePoint d v) = (driftL1 v : Int) := by
    by_cases h₁ : 0 ≤ v.1
    · by_cases h₂ : 0 ≤ v.2
      · exact ⟨.north, by simp only [weight, rotatePoint, driftL1]; omega⟩
      · exact ⟨.west, by simp only [weight, rotatePoint, driftL1]; omega⟩
    · by_cases h₂ : 0 ≤ v.2
      · exact ⟨.east, by simp only [weight, rotatePoint, driftL1]; omega⟩
      · exact ⟨.south, by simp only [weight, rotatePoint, driftL1]; omega⟩
  obtain ⟨d, hd⟩ := rot
  have hi := oriented_highway_speed hc (finiteSupport_rotate hf d) (hh.rotate d)
  rw [hd, ← Int.natCast_mul] at hi
  omega

end LangtonsAnt.RecordFront

