import DiagonalStripVisits

/-!
# A period bound from uniform control of column visits

A positive horizontal period-shift by m sends each phase, after a suitable
number of whole periods, into one common block of m consecutive columns.
The translated occurrence still identifies its phase by its time residue.
Consequently m times a uniform per-column visit bound bounds the period.
-/

namespace LangtonsAnt.DiagonalStrip

theorem x_le_xstart_add_time (s : State) (n : Nat) :
    (run s n).pos.1 ≤ s.pos.1 + (n : Int) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (x_step_bounds s n).2
    omega

theorem x_period_blocks {s : State} {P T : Nat} {m : Int}
    (hp : ∀ t, T ≤ t → (run s (t+P)).pos.1 = (run s t).pos.1 + m)
    (k i : Nat) :
    (run s (T + P*k+i)).pos.1 = (run s (T+i)).pos.1 + (k : Int)*m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show T + P*(k+1)+i = T + P*k+i+P by rw [Nat.mul_succ]; omega,
      hp _ (by omega), ih, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

/-- For each phase there is an occurrence in the m columns x₀+1 ... x₀+m.
Here x₀ is any horizontal coordinate at least as large as that of the
initial occurrence. -/
theorem sample_phase_in_columns {s : State} {P T i : Nat} {m x₀ : Int}
    (hm : 0 < m) (hi : i < P)
    (hp : ∀ t, T ≤ t → (run s (t+P)).pos.1 = (run s t).pos.1 + m)
    (hx₀ : (run s (T+i)).pos.1 ≤ x₀) :
    ∃ n, (n-T)%P = i ∧ ∃ j < m.toNat, (run s n).pos.1 = x₀+1+(j:Int) := by
  let x := (run s (T+i)).pos.1
  let d := x₀ - x
  let k := (d/m).toNat+1
  have hd : 0 ≤ d := by dsimp [d,x]; omega
  have hq : 0 ≤ d/m := Int.ediv_nonneg hd (Int.le_of_lt hm)
  have hr : 0 ≤ d%m := Int.emod_nonneg _ (by omega)
  have hr' : d%m < m := Int.emod_lt_of_pos _ hm
  let j := (m-d%m-1).toNat
  have hj : (j : Int) = m-d%m-1 := Int.toNat_of_nonneg (by omega)
  refine ⟨T+P*k+i, ?_, j, by omega, ?_⟩
  · rw [show T+P*k+i-T = P*k+i by omega, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hi]
  · rw [x_period_blocks hp, hj]
    change x + ((k : Nat) : Int)*m = _
    have hk : (k : Int) = d/m + 1 := by
      dsimp only [k]
      rw [Int.natCast_add, Int.toNat_of_nonneg hq]
      rfl
    rw [hk, Int.add_mul, Int.one_mul]
    have he := Int.ediv_mul_add_emod d m
    have hd' : d = x₀ - x := rfl
    omega

private theorem bounded_witnesses {α : Type} (xs : List α) (q : α → Nat → Prop)
    (h : ∀ x ∈ xs, ∃ n, q x n) :
    ∃ N, ∀ x ∈ xs, ∃ n < N, q x n := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons a xs ih =>
    obtain ⟨n,hn⟩ := h a (by simp)
    obtain ⟨N,hN⟩ := ih (fun x hx => h x (by simp [hx]))
    refine ⟨N+n+1, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨n, by omega, hn⟩
    · obtain ⟨t,ht,hq⟩ := hN x hx
      exact ⟨t, by omega, hq⟩

private theorem column_lists_length_le {α β : Type} (xs : List α) (f : α → List β)
    (K : Nat) (h : ∀ x ∈ xs, (f x).length ≤ K) :
    (xs.flatMap f).length ≤ xs.length*K := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have hs := ih (fun x hx => h x (by simp [hx]))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Only a translational recurrence of x and the bound on column visits are
needed. Heading and colour recurrence are not used. -/
theorem period_le_of_column_visits {s : State} {P T K : Nat} {m : Int}
    (hm : 0 < m)
    (hcol : ∀ x n, (columnTimes s x n).length ≤ K)
    (hp : ∀ t, T ≤ t → (run s (t+P)).pos.1 = (run s t).pos.1 + m) :
    P ≤ m.toNat*K := by
  let X := s.pos.1 + ((T+P : Nat) : Int)
  let q := fun i n => (n-T)%P = i ∧ ∃ j < m.toNat, (run s n).pos.1 = X+1+(j:Int)
  obtain ⟨N,hN⟩ := bounded_witnesses (List.range P) q (by
    intro i hi
    have hlt : i < P := List.mem_range.mp hi
    exact sample_phase_in_columns hm hlt hp (by
      have hb := x_le_xstart_add_time s (T+i)
      dsimp only [X]
      omega))
  let ys := (List.range m.toNat).flatMap (fun (j : Nat) => columnTimes s (X+1+(j:Int)) N)
  have hsub : List.range P ⊆ ys.map (fun n => (n-T)%P) := by
    intro i hi
    obtain ⟨n,hn,hmod,j,hj,hx⟩ := hN i hi
    exact List.mem_map.mpr ⟨n, List.mem_flatMap.mpr
      ⟨j,List.mem_range.mpr hj,mem_columnTimes.mpr ⟨hn,hx⟩⟩, hmod⟩
  have hle := List.nodup_range.length_le_of_subset hsub
  simp only [List.length_range, List.length_map] at hle
  refine Nat.le_trans hle ?_
  have hy := column_lists_length_le (List.range m.toNat)
    (fun (j : Nat) => columnTimes s (X+1+(j:Int)) N) K (fun j _ => hcol _ N)
  simpa only [List.length_range, ys] using hy

theorem highway_period_le_of_strip {s : State} {P T : Nat} {m : Int}
    (B : Int) (W : Nat) (hm : 0 < m) (h : HighwayFrom s T P (m,-m))
    (hs : ∀ t, B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+W) :
    P ≤ m.toNat * columnVisitBound W :=
  period_le_of_column_visits hm (columnTimes_length_le s B W hs)
    (fun t ht => congrArg Prod.fst (h t ht).1)

/-- The same estimate for a strip containing only a time tail. -/
theorem highway_period_le_of_tail_strip {s : State} {P T : Nat} {m : Int}
    (B : Int) (W S : Nat) (hm : 0 < m) (h : HighwayFrom s T P (m,-m))
    (hs : ∀ t, S ≤ t → B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+W) :
    P ≤ m.toNat * columnVisitBound W := by
  have hh : HighwayFrom (run s (S+T)) 0 P (m,-m) := by
    intro t _
    simpa only [← run_add, Nat.add_assoc] using h (S+T+t) (by omega)
  exact highway_period_le_of_strip B W hm hh (fun t => by
    rw [← run_add]
    exact hs (S+T+t) (by omega))

end LangtonsAnt.DiagonalStrip
