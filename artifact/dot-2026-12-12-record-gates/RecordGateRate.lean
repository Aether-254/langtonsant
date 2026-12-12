import RecordGate

/-! The 35-step pair deadline gives a half-integral speed bound;
doubling time avoids division and rounding in all intermediate steps. -/
namespace LangtonsAnt.RecordFront.Gated

set_option exponentiation.threshold 8192

theorem launch_delay {s : State}
    (hc : Valid 35 4 (2^3935) 0) (hs : Launch s) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ 4 ∧ ∀ n : Nat, weight s.pos + 2 * (k:Int) ≤
      weight (run s n).pos → 35*k ≤ n := by
  let b := translate (negPoint s.pos) s
  have ha : Agree b.board (2^3935) 0 := by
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
The last unfinished block can account for at most seven levels. -/
theorem launch_speed {s : State}
    (hc : Valid 35 4 (2^3935) 0) (hs : Launch s) (n : Nat) :
    35 * (weight (run s n).pos - weight s.pos - 7) ≤ 2 * (n : Int) := by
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
      have hf : 35 * (weight (run s n).pos - weight s.pos - 7) =
          35 * (weight (run s n).pos - L - 7) + 2 * (35 * (k:Int)) := by
        have hsplit : weight (run s n).pos - weight s.pos - 7 =
            (weight (run s n).pos - L - 7) + 2*k := by unfold L; omega
        omega
      rw [hf]
      omega
    · have hneg : weight (run s n).pos - weight s.pos - 7 ≤ 0 := by
        unfold L at htop
        omega
      exact Int.le_trans (Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hneg) (by omega)

/-- Ahead of the initial support the first correctly oriented record has a
launch. Merely retaining the first ten levels gives uniform startup. -/
theorem half_plane_speed {s : State} {B : Int}
    (hc : Valid 35 4 (2^3935) 0)
    (hp : weight s.pos ≤ B) (hw : ∀ p, B < weight p → s.board p = false)
    (n : Nat) :
    35 * (weight (run s n).pos - B - 10) ≤ 2 * (n : Int) := by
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
  · have hneg : weight (run s n).pos - B - 10 ≤ 0 := by omega
    exact Int.le_trans (Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hneg) (by omega)

/-- An arbitrarily long translating tail cancels the startup constant. -/
theorem oriented_speed {s : State} {T P : Nat} {v : Point}
    (hc : Valid 35 4 (2^3935) 0)
    (hf : FiniteSupport s.board) (hh : HighwayFrom s T P v) :
    35 * weight v ≤ 2*(P:Int) := by
  obtain ⟨B, hp, hw⟩ := support_bound hf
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
  let k := (2*(T:Int) - 35*(weight (run s T).pos - B - 10)).toNat + 1
  have hu := half_plane_speed hc hp hw (T+k*P)
  rw [ha, show ((T+k*P : Nat) : Int) = (T:Int) + (k:Int)*P by
    simp only [Int.natCast_add, Int.natCast_mul]] at hu
  have hl := Int.mul_le_mul_of_nonneg_left
    (show 2 * (P:Int)+1 ≤ 35*weight v by omega) (show 0 ≤ (k:Int) by omega)
  rw [Int.mul_add, Int.mul_one, Int.mul_left_comm (k:Int) 2,
      Int.mul_left_comm (k:Int) 35] at hl
  have hk : 2*(T:Int) - 35*(weight (run s T).pos - B - 10) < (k:Int) := by
    unfold k; omega
  omega

theorem highway_speed {s : State} {T P : Nat} {v : Point}
    (hc : Valid 35 4 (2^3935) 0)
    (hf : FiniteSupport s.board) (hh : HighwayFrom s T P v) :
    35 * driftL1 v ≤ 2 * P := by
  have rot : ∃ d : Direction, weight (rotatePoint d v) = (driftL1 v : Int) := by
    by_cases h₁ : 0 ≤ v.1
    · by_cases h₂ : 0 ≤ v.2
      · exact ⟨.north, by simp only [weight, rotatePoint, driftL1]; omega⟩
      · exact ⟨.west, by simp only [weight, rotatePoint, driftL1]; omega⟩
    · by_cases h₂ : 0 ≤ v.2
      · exact ⟨.east, by simp only [weight, rotatePoint, driftL1]; omega⟩
      · exact ⟨.south, by simp only [weight, rotatePoint, driftL1]; omega⟩
  obtain ⟨d, hd⟩ := rot
  have hi := oriented_speed hc (finiteSupport_rotate hf d) (hh.rotate d)
  rw [hd] at hi
  omega

theorem eventually_bounded_speed {s : State}
    (hc : Valid 35 4 (2^3935) 0)
    (hf : FiniteSupport s.board) :
    ∃ C : Int, ∀ n : Nat, 35 * weight (run s n).pos ≤ 2*(n:Int) + C := by
  obtain ⟨B, hp, hw⟩ := support_bound hf
  refine ⟨35*B + 350, ?_⟩
  intro n
  have h := half_plane_speed hc hp hw n
  rw [Int.mul_sub, Int.mul_sub] at h
  omega

/-- Four orientations of the preceding half-plane estimate bound the full
L¹ distance with a common additive constant, also on nonperiodic runs. -/
theorem finite_support_cone {s : State}
    (hc : Valid 35 4 (2^3935) 0) (hf : FiniteSupport s.board) :
    ∃ C : Int, ∀ n : Nat, 35 * driftL1 (run s n).pos ≤ 2*(n:Int) + C := by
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

end LangtonsAnt.RecordFront.Gated

