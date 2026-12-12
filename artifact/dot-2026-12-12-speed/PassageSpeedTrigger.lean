import PassagePacking

/-!
# A finite speed trigger

If the number of fresh columns reached at the current horizon M exceeds
(M + cost(2D,2D))/D, some prefix has already triggered a recentered stack
collision and certified a translating tail. D is arbitrary. The threshold
is a theoretical bound and not intended for numerical evaluation.
-/
namespace LangtonsAnt.FinitePassage
open EastExcursionReplay DiagonalStrip

/-- Total number of observed eastward entries on the selected cuts. -/
def total (s : State) (N : Nat) (xs : List Int) : Nat :=
  (xs.map fun X => (stack X s N).length).sum

theorem total_step (s : State) (n : Nat) (xs : List Int) (hn : xs.Nodup) :
    total s (n+1) xs ≤ total s n xs +
      if (run s (n+1)).pos.1 ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp [total]
  | cons X xs ih =>
    obtain ⟨hnx,hns⟩ := List.nodup_cons.mp hn
    have h := ih hns
    have hrec (N : Nat) :
        total s N (X :: xs) = (stack X s N).length + total s N xs := by
      simp only [total, List.map_cons, List.sum_cons]
    rw [hrec,hrec,stack]
    by_cases hX : (run s (n+1)).pos.1 = X
    · rw [ite_eq_left (List.mem_cons.mpr (Or.inl hX))]
      rw [hX,ite_eq_right hnx] at h
      split
      · rw [List.length_cons]; omega
      · omega
    · rw [ite_eq_right (fun hcross => hX (by
        have hh := x_step_bounds s n
        omega))]
      simp only [List.mem_cons, hX, false_or]
      omega

theorem total_le (s : State) (N : Nat) (xs : List Int) (hn : xs.Nodup) :
    total s N xs ≤ N := by
  induction N with
  | zero =>
    clear hn
    induction xs with
    | nil => simp [total]
    | cons X xs ih =>
      have he : total s 0 (X :: xs) = total s 0 xs := by simp [total, stack]
      rw [he]
      exact ih
  | succ n ih =>
    have h := total_step s n xs hn
    split at h <;> omega

theorem expensive_bound {s : State} {N D : Nat} {xs : List Int}
    (hn : xs.Nodup) (hc : ∀ X ∈ xs, D ≤ (stack X s N).length) :
    D * xs.length ≤ N := by
  apply Nat.le_trans _ (total_le s N xs hn)
  clear hn
  induction xs with
  | nil => simp
  | cons X xs ih =>
    have h := ih (fun Y hy => hc Y (List.mem_cons_of_mem X hy))
    have hx := hc X (by simp)
    have he : total s N (X :: xs) = (stack X s N).length + total s N xs := by
      simp [total]
    rw [he, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

/-- An additive threshold for reaching many fresh cuts. Under the no-
collision condition, the estimate holds at every horizon, at every scale. -/
theorem distinct_length_bound {s : State} {A : Int} {M : Nat}
    (h₀ : s.pos.1 < A) (hd : DistinctThrough s A M)
    (D : Nat) (xs : List Int) (hn : xs.Nodup)
    (hx : ∀ X ∈ xs, A ≤ X ∧ X ≤ (run s M).pos.1) :
    D * xs.length ≤ M + cost (2*D) (2*D) := by
  obtain ⟨ys,zs,ny,nz,hl,hy,hz⟩ := split_list xs
    (fun X => (stack X s M).length ≤ 2*D) hn
  have h1 : 2*D * ys.length ≤ M-0+cost (2*D) (2*D) := by
    apply cheap_bound h₀ hd _ _ M (by omega) 0 M ys ny
    intro X h
    obtain ⟨hx',hs⟩ := hy X h
    obtain ⟨ha,he⟩ := hx X hx'
    exact ⟨ha,he,hs,by omega,(first_spec he).1⟩
  have h2 : 2*D * zs.length ≤ M := by
    apply expensive_bound (s := s) nz
    intro X h
    have := (hz X h).2
    omega
  rw [Nat.mul_assoc] at h1 h2
  rw [hl,Nat.mul_add]
  omega

/-- Number of cuts from A through the current x coordinate, inclusive. -/
def reach (s : State) (A : Int) (M : Nat) : Nat :=
  ((run s M).pos.1 + 1 - A).toNat

theorem distinct_reach_bound {s : State} {A : Int} {M : Nat}
    (h₀ : s.pos.1 < A) (hd : DistinctThrough s A M) (D : Nat) :
    D * reach s A M ≤ M + cost (2*D) (2*D) := by
  let xs := (List.range (reach s A M)).map fun j : Nat => A + j
  have hn : xs.Nodup :=
    List.nodup_iff_pairwise_ne.mpr ((List.nodup_iff_pairwise_ne.mp List.nodup_range).map
      (fun j : Nat => A+j) (fun _ _ h => by omega))
  have hx : ∀ X ∈ xs, A ≤ X ∧ X ≤ (run s M).pos.1 := by
    intro X h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp hj
    unfold reach at this
    omega
  simpa only [xs,List.length_map,List.length_range] using distinct_length_bound h₀ hd D xs hn hx

/-- At least one full translating cycle has already occurred by M.
Only the forward half-plane initially needs to be white. -/
theorem finite_speed_trigger {s : State} {A : Int} {M D : Nat}
    (h₀ : s.pos.1 < A) (hw : ∀ p : Point, A ≤ p.1 → s.board p = false)
    (hfast : M + cost (2*D) (2*D) < D * reach s A M) :
    ∃ u P : Nat, ∃ v : Point, 0 < P ∧ u+P ≤ M ∧ 0 < v.1 ∧ HighwayFrom s u P v ∧
      ∀ k, readColor s (u+k+P) = readColor s (u+k) := by
  have h : ¬ DistinctThrough s A M := fun hd =>
    Nat.not_le.mpr hfast (distinct_reach_bound h₀ hd D)
  unfold DistinctThrough at h
  simp only [Classical.not_forall, Classical.not_not] at h
  obtain ⟨N,hN,X,Y,hx,hxy,hy,H,J,he⟩ := h
  obtain ⟨u,P,hp,hum,hh,hr⟩ := finite_passage_shift (s := s) (N := N)
    (Int.lt_of_lt_of_le h₀ hx) hxy (fun p h => hw p (Int.le_trans hx h)) hy he
  exact ⟨u,P,(Y-X,J-H-(Y-X)),hp,by omega,by dsimp; omega,hh,hr⟩

#print axioms total_le
#print axioms distinct_reach_bound
#print axioms finite_speed_trigger
end LangtonsAnt.FinitePassage

