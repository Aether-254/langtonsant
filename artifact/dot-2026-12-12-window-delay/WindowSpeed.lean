import WindowDelay10

/-!
# Charging ordered cuts to actual eastward steps

Only the endpoint and a finite window hypothesis are needed. First the
number of entries through each vertical cut is converted to a horizontal
step count; a one-bit horizontal-phase correction then gives elapsed time.
-/

namespace LangtonsAnt.WhiteBarrier.RecordDelay
open EastExcursionReplay

variable {s : State} {X Y B : Int} {N : Nat}

theorem Window.shift (a : Window s X B N) (hy : X ≤ Y) : Window s Y B N :=
  ⟨by have := a.start; omega,fun p hp => a.clean p (by omega),a.axis,a.strip⟩

theorem nine_entries (a : Window s X B N) (hend : X+7 ≤ (run s N).pos.1) :
    9 ≤ (eastEntries X s N).length :=
  arrivals (by omega) (wait8 a hend)

def eastMoves (s : State) (N : Nat) : List Nat :=
  (List.range N).filter (fun e => decide ((run s e).pos.1 < (run s (e+1)).pos.1))

def hbit (s : State) : Int := if s.dir.horizontal then 1 else 0

private theorem one_charge (u : State) :
    4 * (if u.pos.1 < (step u).pos.1 then (1:Int) else 0) + 2*u.pos.1 + hbit u =
      1 + 2*(step u).pos.1 + hbit (step u) := by
  cases hd : u.dir <;> cases hc : u.board u.pos <;>
    simp [hbit,step,turn,hd,hc,Direction.horizontal,Direction.left,Direction.right,move] <;> omega

theorem east_charge (s : State) (N : Nat) :
    4*((eastMoves s N).length : Int) + 2*s.pos.1 + hbit s =
      (N:Int)+2*(run s N).pos.1 + hbit (run s N) := by
  induction N with
  | zero => simp [eastMoves]
  | succ N ih =>
    have hs := one_charge (run s N)
    have hc : (eastMoves s (N+1)).length = (eastMoves s N).length +
        (if (run s N).pos.1 < (step (run s N)).pos.1 then 1 else 0) := by
      by_cases h : (run s N).pos.1 < (step (run s N)).pos.1 <;>
        simp [eastMoves,List.range_succ,run_succ,h]
    rw [hc,run_succ]
    split at hs <;> split <;> omega

def series (s : State) (N : Nat) (X : Int) : Nat → List Nat
  | 0 => []
  | n+1 => series s N X n ++ eastEntries (X+n) s N

theorem series_member {e n : Nat} (he : e ∈ series s N X n) :
    e ∈ eastMoves s N ∧ (run s (e+1)).pos.1 < X+n := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [series,List.mem_append] at he
    rcases he with hp|hl
    · have := ih hp
      exact ⟨this.1,by omega⟩
    · obtain ⟨hn,hc⟩ := mem_eastEntries.mp hl
      have hx : (run s (e+1)).pos.1 = X+n := congrArg Prod.fst (crossing_pose hc).1
      have hw : (run s e).pos.1 < X+n := Int.lt_of_not_ge hc.1
      exact ⟨List.mem_filter.mpr ⟨List.mem_range.mpr hn,decide_eq_true (by omega)⟩,by omega⟩

theorem series_length (s : State) (N : Nat) (X : Int) (n : Nat) :
    (series s N X n).length ≤ (eastMoves s N).length := by
  have hn : (series s N X n).Nodup := by
    induction n with
    | zero => exact List.nodup_nil
    | succ n ih =>
      rw [series,List.nodup_append]
      refine ⟨ih,List.filter_sublist.nodup List.nodup_range,?_⟩
      intro a ha b hb he
      have hx := (series_member ha).2
      have hx' : (run s (b+1)).pos.1 = X+n :=
        congrArg Prod.fst (crossing_pose (mem_eastEntries.mp hb).2).1
      rw [he] at hx
      omega
  exact hn.length_le_of_subset (fun _ he => (series_member he).1)

private theorem one_entry (h0 : s.pos.1 < X) (he : X ≤ (run s N).pos.1) :
    1 ≤ (eastEntries X s N).length := by
  obtain ⟨t,ht,hx,hmin⟩ := least_witness (fun t => East X (run s t)) N he
  have hp : t ≠ 0 := by
    intro h
    rw [h,run_zero] at hx
    change X ≤ s.pos.1 at hx
    omega
  obtain ⟨j,rfl⟩ : ∃ j, t=j+1 := ⟨t-1,by omega⟩
  have hm : j ∈ eastEntries X s N :=
    mem_eastEntries.mpr ⟨by omega,hmin j (by omega),hx⟩
  exact List.length_pos_of_mem hm

private theorem basic_entries (s : State) (N n : Nat)
    (hend : s.pos.1+n ≤ (run s N).pos.1) :
    n ≤ (series s N (s.pos.1+1) n).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    specialize ih (by omega)
    have := one_entry (s:=s) (X:=s.pos.1+1+n) (N:=N) (by omega) (by omega)
    rw [series,List.length_append]
    omega

/-- A baseline fee of one east crossing applies even before the fresh
window. On the first A cuts add eight more visits; on its first C≤A cuts
add two more. The horizontal phase accounts for the single unit of slack.
-/
theorem charge_cuts {A C : Nat} (hw : s.pos.1 < X) (hx : X ≤ (run s N).pos.1)
    (ha : X+(A:Int) ≤ (run s N).pos.1+1) (hc : C ≤ A)
    (h9 : ∀ j : Nat, j < A → 9 ≤ (eastEntries (X+j) s N).length)
    (h11 : ∀ j : Nat, j < C → 11 ≤ (eastEntries (X+j) s N).length) :
    2*((run s N).pos.1-s.pos.1) + 32*(A:Int) + 8*(C:Int) ≤ (N:Int)+1 := by
  let d := (X-s.pos.1-1).toNat
  let total := ((run s N).pos.1-X+1).toNat
  have hd : s.pos.1+1+d = X := by dsimp [d]; omega
  have he : X+total = (run s N).pos.1+1 := by dsimp [total]; omega
  have hsum (n : Nat) (hn : n ≤ total) :
      d+n+8*min n A+2*min n C ≤ (series s N (s.pos.1+1) (d+n)).length := by
    induction n with
    | zero =>
      have := basic_entries s N d (by omega)
      simp only [Nat.add_zero]; omega
    | succ n ih =>
      specialize ih (by omega)
      have h1 := one_entry (s:=s) (X:=X+n) (N:=N) (by omega) (by omega)
      rw [←Nat.add_assoc,series,List.length_append]
      have heq : s.pos.1+1+((d+n:Nat):Int) = X+n := by omega
      rw [heq]
      by_cases hn' : n < C
      · have := h11 n hn'; omega
      · by_cases hna : n < A
        · have := h9 n hna; omega
        · omega
  have heast := Nat.le_trans (hsum total (Nat.le_refl _)) (series_length _ _ _ _)
  have hpay := east_charge s N
  have hbit_bound (u : State) : 0 ≤ hbit u ∧ hbit u ≤ 1 := by
    unfold hbit
    split <;> omega
  have hstart := hbit_bound s
  have hend := hbit_bound (run s N)
  omega

theorem finite_delay (a : Window s X B N) (hx : X ≤ (run s N).pos.1) :
    2*((run s N).pos.1-s.pos.1) + 32*((((run s N).pos.1-X-6).toNat):Int) ≤ (N:Int)+1 := by
  have h := charge_cuts (s:=s) (X:=X) (N:=N) (A:=((run s N).pos.1-X-6).toNat) (C:=0)
    (by have := a.start; omega) hx (by omega) (Nat.zero_le _)
    (fun j hj => nine_entries (a.shift (Y:=X+j) (by omega)) (by omega)) (by intro j hj; omega)
  omega

#print axioms nine_entries
#print axioms charge_cuts
#print axioms finite_delay

theorem eleven_entries (a : Window s X B N) (hend : X+13 ≤ (run s N).pos.1)
    (hn : ∀ j, j ≤ N → ¬ WidthTen.AtSeed B (run s j)) :
    11 ≤ (eastEntries X s N).length :=
  arrivals (by omega) (wait10 a hend (fun _ => hn))

theorem nonseed_delay (a : Window s X B N) (hx : X ≤ (run s N).pos.1)
    (hn : ∀ j, j ≤ N → ¬ WidthTen.AtSeed B (run s j)) :
    2*((run s N).pos.1-s.pos.1) + 32*((((run s N).pos.1-X-6).toNat):Int) +
      8*((((run s N).pos.1-X-12).toNat):Int) ≤ (N:Int)+1 :=
  charge_cuts (s:=s) (X:=X) (N:=N) (A:=((run s N).pos.1-X-6).toNat)
    (C:=((run s N).pos.1-X-12).toNat)
    (by have := a.start; omega) hx (by omega) (by omega)
    (fun j hj => nine_entries (a.shift (Y:=X+j) (by omega)) (by omega))
    (fun j hj => eleven_entries (a.shift (Y:=X+j) (by omega)) (by omega) hn)

/-- A fast finite crossing is already a conclusive canonical seed witness.
No hypothesis on later motion is required. -/
theorem fast_seed (a : Window s X B N)
    (hfast : (N:Int)+267 < 42*((run s N).pos.1-X)) :
    ∃ j, j ≤ N ∧ WidthTen.AtSeed B (run s j) := by
  apply Classical.byContradiction
  intro hnone
  have hn : ∀ j, j ≤ N → ¬ WidthTen.AtSeed B (run s j) :=
    fun j hj hs => hnone ⟨j,hj,hs⟩
  have hstart := a.start
  have := nonseed_delay a (by omega) hn
  omega

theorem fast_standard (a : Window s X B N)
    (hfast : (N:Int)+267 < 42*((run s N).pos.1-X)) :
    ∃ T, StandardHighwayFrom s T (2,-2) := by
  obtain ⟨j,_,hy,hd,hb⟩ := fast_seed a hfast
  obtain ⟨T,h⟩ := WidthTen.canonical_seed (s:=run s j) rfl hy hd hb
  exact ⟨j+T,WidthTen.standard_of_suffix h⟩

theorem finite_rate (a : Window s X B N) :
    34*((run s N).pos.1-X) ≤ (N:Int)+171 := by
  by_cases hx : X ≤ (run s N).pos.1
  · have := finite_delay a hx
    have := a.start
    omega
  · omega

#print axioms eleven_entries
#print axioms nonseed_delay
#print axioms fast_seed
#print axioms fast_standard
#print axioms finite_rate

private theorem blocks {P T R : Nat} {v : Point} (h : HighwayFrom s T P v)
    (hr : T ≤ R) (k : Nat) :
    (run s (R+P*k)).pos.1 = (run s R).pos.1 + (k:Int)*v.1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,(h _ (by omega)).1]
    change (run s (R+P*k)).pos.1 + v.1 = _
    rw [ih,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

theorem periodic_east {P T : Nat} {v : Point} (hf : FiniteSupport s.board)
    (hs : ∀ n, B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+10)
    (h : HighwayFrom s T P v) : 42*v.1 ≤ P := by
  by_cases hh : ∃ t, StandardHighwayFrom s t (2,-2)
  · obtain ⟨t,ht⟩ := hh
    have h1 := blocks (R:=T+t) h (by omega) 104
    have h2 := blocks (R:=T+t) ht.1 (by omega) P
    rw [Nat.mul_comm 104 P] at h2
    change (run s (T+t+P*104)).pos.1 = (run s (T+t)).pos.1+(P:Int)*2 at h2
    omega
  obtain ⟨L,h0,hw⟩ := DiagonalStrip.fresh_east_cut hf
  have ha := tight_strip_axis s hf B 0 (fun n _ => hs n)
  have hwin (n : Nat) : Window s (L+10) B n :=
    ⟨by omega,fun p hp _ _ => hw p (by omega),ha,fun i _ => hs i⟩
  apply Classical.byContradiction
  intro htoo
  let k := ((T:Int)+267+42*(L+10-(run s T).pos.1)).toNat+1
  have hd := blocks h (Nat.le_refl T) k
  have hn := Int.mul_le_mul_of_nonneg_left
    (show (P:Int)+1 ≤ 42*v.1 by omega) (show (0:Int) ≤ (k:Int) by omega)
  rw [Int.mul_add,Int.mul_one,Int.mul_comm (k:Int) (P:Int),
    ←Int.mul_assoc,Int.mul_comm (k:Int) 42,Int.mul_assoc] at hn
  apply hh
  apply fast_standard (hwin (T+P*k))
  rw [hd,Int.natCast_add,Int.natCast_mul]
  dsimp only [k] at *
  omega

/-- No assumption of primitivity or prior global capture is used. -/
theorem periodic_rate {P T S : Nat} {v : Point} (hf : FiniteSupport s.board)
    (hs : ∀ n, S ≤ n → B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+10)
    (h : HighwayFrom s T P v) : 42*v.1.natAbs ≤ P := by
  have hs' (n : Nat) : B ≤ weight (run (run s S) n).pos ∧
      weight (run (run s S) n).pos ≤ B+10 := by
    rw [←run_add]
    exact hs _ (by omega)
  have h' : HighwayFrom (run s S) T P v := by
    intro t ht
    rw [←run_add,←run_add,←Nat.add_assoc]
    exact h _ (by omega)
  have hf' := finiteSupport_run s hf S
  have hpos := periodic_east hf' hs' h'
  have hrot (n : Nat) :
      -B-10 ≤ weight (run (rotateState .south (run s S)) n).pos ∧
      weight (run (rotateState .south (run s S)) n).pos ≤ -B-10+10 := by
    rw [rotate_run]
    obtain ⟨hlo,hhi⟩ := hs' n
    change -B-10 ≤ -(run (run s S) n).pos.1 + -(run (run s S) n).pos.2 ∧
      -(run (run s S) n).pos.1 + -(run (run s S) n).pos.2 ≤ -B-10+10
    unfold weight at hlo hhi
    omega
  have hneg := periodic_east (finiteSupport_rotate hf' .south) hrot (h'.rotate .south)
  change 42*(-v.1) ≤ P at hneg
  omega

#print axioms periodic_east
#print axioms periodic_rate

end LangtonsAnt.WhiteBarrier.RecordDelay
