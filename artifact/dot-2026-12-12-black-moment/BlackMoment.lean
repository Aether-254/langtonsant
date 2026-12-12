import PeriodicGrowth
import BlankHighway

namespace LangtonsAnt.BlackMoment

def value (f : Point → Int) (b : List Point) : Int := (b.map f).sum

private theorem filter_moment (f : Point → Int)
    {xs : List Point} (hd : xs.Nodup) {p : Point} (hp : p∈xs) :
    value f (xs.filter (fun x => x != p)) + f p = value f xs := by
  induction xs with
  | nil => simp at hp
  | cons x xs ih =>
    obtain ⟨hx,hd'⟩ := List.nodup_cons.mp hd
    rcases List.mem_cons.mp hp with he|hm
    · subst x
      have hkeep : xs.filter (fun y => y != p) = xs := by
        apply List.filter_eq_self.mpr
        intro y hy
        simp only [bne_iff_ne]
        exact fun h => hx (h ▸ hy)
      simp [value,hkeep,Int.add_comm]
    · have hx' : x ≠ p := fun h => hx (h ▸ hm)
      have hxb : (x != p) = true := bne_iff_ne.mpr hx'
      have hh := ih hd' hm
      simp only [List.filter_cons,hxb,ite_true,value,List.map_cons,List.sum_cons] at *
      omega

theorem step_moment (f : Point → Int) (s : FiniteState) (hd : s.black.Nodup) :
    value f s.step.black - value f s.black =
      turnSign (s.toState.board s.pos) * f s.pos := by
  by_cases h : s.pos ∈ s.black
  · have hp := filter_moment f hd h
    simp only [FiniteState.step,toggleCells,FiniteState.toState,h,decide_true,ite_true,turnSign] 
    simp only [Int.neg_mul,Int.one_mul]
    omega
  · simp only [FiniteState.step,toggleCells,FiniteState.toState,h,decide_false,turnSign,
      Bool.false_eq_true,ite_false,Int.one_mul,value,List.map_cons,List.sum_cons]
    omega

def moment (s : FiniteState) (f : Point → Int) (n : Nat) : Int :=
  value f (s.run n).black

def impulse (s : FiniteState) (f : Point → Int) (n : Nat) : Int :=
  turnSign (readColor s.toState n) * f (run s.toState n).pos

def block (s : FiniteState) (f : Point → Int) (t P : Nat) : Int :=
  ((List.range P).map (fun i => impulse s f (t+i))).sum

theorem one_step (s : FiniteState) (f : Point → Int) (hd : s.black.Nodup) (n : Nat) :
    moment s f (n+1)-moment s f n = impulse s f n := by
  have h := step_moment f (s.run n) (s.nodup_run hd n)
  unfold impulse readColor
  rw [← FiniteState.toState_run]
  exact h

theorem over_block (s : FiniteState) (f : Point → Int) (hd : s.black.Nodup) (t P : Nat) :
    moment s f (t+P)-moment s f t = block s f t P := by
  induction P with
  | zero => simp [block]
  | succ P ih =>
    have h := one_step s f hd (t+P)
    simp only [Nat.add_assoc,block,List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton] at *
    omega

private theorem changes_add (xs : List Nat) (a b : Nat → Int) :
    (xs.map (fun i => a i + b i)).sum = (xs.map a).sum + (xs.map b).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem changes_scale (xs : List Nat) (a : Nat → Int) (c : Int) :
    (xs.map (fun i => a i * c)).sum = (xs.map a).sum * c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,Int.add_mul]

theorem block_shift {s : FiniteState} {T P : Nat} {v : Point}
    (h : HighwayFrom s.toState T P v) {f : Point → Int}
    (hf : ∀ p q : Point, f (addPoint p q)=f p+f q) {t : Nat} (ht : T≤t) :
    block s f (t+P) P = block s f t P +
      wordGrowthInt P (fun i => readColor s.toState (t+i)) * f v := by
  have stepShift (i : Nat) :
      impulse s f (t+P+i) = impulse s f (t+i) +
        turnSign (readColor s.toState (t+i)) * f v := by
    have hpos := (h (t+i) (by omega)).1
    change (run s.toState (t+i+P)).pos = addPoint (run s.toState (t+i)).pos v at hpos
    have hread := h.reads_periodic (n:=t+i) (by omega)
    unfold impulse
    rw [show t+P+i=t+i+P by omega,hread,hpos,hf,Int.mul_add]
  unfold block
  rw [show (List.range P).map (fun i => impulse s f (t+P+i)) =
      (List.range P).map (fun i => impulse s f (t+i) +
        turnSign (readColor s.toState (t+i)) * f v) from List.map_congr_left (fun i _ => stepShift i)]
  rw [changes_add,changes_scale,wordGrowthInt_eq_sum_turnSign]

/-- Exact second difference of the first moment of the black cells under
any additive integer coordinate, over two consecutive translating periods. -/
theorem second_difference {s : FiniteState} (hd : s.black.Nodup) {T P : Nat} {v : Point}
    (h : HighwayFrom s.toState T P v) {f : Point → Int}
    (hf : ∀ p q : Point, f (addPoint p q)=f p+f q) {t : Nat} (ht : T≤t) :
    moment s f (t+P+P)+moment s f t-2*moment s f (t+P) =
      wordGrowthInt P (fun i => readColor s.toState (t+i)) * f v := by
  have h₁ := over_block s f hd t P
  have h₂ := over_block s f hd (t+P) P
  have h₃ := block_shift h hf ht
  omega

theorem growth_from_tail_start {s : FiniteState} {T P : Nat} {v : Point}
    (h : HighwayFrom s.toState T P v) {t : Nat} (ht : T≤t) :
    wordGrowthInt P (fun i => readColor s.toState (t+i)) =
      wordGrowthInt P (fun i => readColor s.toState (T+i)) := by
  have p (i : Nat) : readColor s.toState (T+(i+P))=readColor s.toState (T+i) := by
    rw [← Nat.add_assoc]
    exact h.reads_periodic (by omega)
  simpa only [← Nat.add_assoc,show T+(t-T)=t by omega] using wordGrowthInt_shift_periodic (w:=fun i => readColor s.toState (T+i)) p (t-T)

theorem second_difference_growth {s : FiniteState} (hd : s.black.Nodup) {T P : Nat} {v : Point}
    (h : HighwayFrom s.toState T P v) (hp : 0<P) {f : Point → Int}
    (hf : ∀ p q : Point, f (addPoint p q)=f p+f q) {t : Nat} (ht : T≤t) :
    moment s f (t+P+P)+moment s f t-2*moment s f (t+P) =
      (wordGrowth P (fun i => readColor s.toState (T+i)) : Int) * f v := by
  rw [second_difference hd h hf ht,growth_from_tail_start h ht,
    (periodic_tail_consistent_at_start s.finiteSupport hp h).growth_eq_turn_balance]

theorem standard_second_difference {s : FiniteState} (hd : s.black.Nodup) {T : Nat} {v : Point}
    (h : StandardHighwayFrom s.toState T v) {f : Point → Int}
    (hf : ∀ p q : Point, f (addPoint p q)=f p+f q) {t : Nat} (ht : T≤t) :
    moment s f (t+104+104)+moment s f t-2*moment s f (t+104) = 12 * f v := by
  rw [second_difference hd h.1 hf ht,growth_from_tail_start h.1 ht]
  rw [show (fun i => readColor s.toState (T+i)) = certifiedColor from
    funext (fun i => (h.2 i).trans (standardColor_eq_certifiedColor i))]
  rw [standard_word_growthInt]

theorem direction_strictly_convex {s : FiniteState} (hd : s.black.Nodup) {T P : Nat} {v : Point}
    (h : HighwayFrom s.toState T P v) (hp : 0<P) {f : Point → Int}
    (hf : ∀ p q : Point, f (addPoint p q)=f p+f q) (hv : 0<f v) {t : Nat} (ht : T≤t) :
    8*f v ≤ moment s f (t+P+P)+moment s f t-2*moment s f (t+P) := by
  rw [second_difference_growth hd h hp hf ht]
  exact Int.mul_le_mul_of_nonneg_right (by
    have hg := periodic_tail_eight_le_growth s.finiteSupport hp h
    omega) (by omega)

theorem block_arithmetic {s : FiniteState} {T P : Nat} {v : Point}
    (h : HighwayFrom s.toState T P v) {f : Point → Int}
    (hf : ∀ p q : Point, f (addPoint p q)=f p+f q) {t : Nat} (ht : T≤t) (k : Nat) :
    block s f (t+k*P) P = block s f t P +
      (k:Int)*(wordGrowthInt P (fun i => readColor s.toState (T+i)) * f v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : t+(k+1)*P = t+k*P+P := by rw [Nat.add_mul,Nat.one_mul,Nat.add_assoc]
    have ht' : T ≤ t+k*P := by omega
    rw [he,block_shift h hf ht',ih,growth_from_tail_start h ht',Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_assoc]

/-- A closed Newton-form expansion without division or rounding.
Twice the change after k whole periods is twice k times the first
period's change, plus k(k−1) times the constant second difference. -/
theorem moment_quadratic {s : FiniteState} (hd : s.black.Nodup) {T P : Nat} {v : Point}
    (h : HighwayFrom s.toState T P v) {f : Point → Int}
    (hf : ∀ p q : Point, f (addPoint p q)=f p+f q) {t : Nat} (ht : T≤t) (k : Nat) :
    2*(moment s f (t+k*P)-moment s f t) =
      2*(k:Int)*block s f t P +
        (k:Int)*((k:Int)-1)*(wordGrowthInt P (fun i => readColor s.toState (T+i))*f v) := by
  let c := wordGrowthInt P (fun i => readColor s.toState (T+i))*f v
  let b := block s f t P
  change _ = 2*(k:Int)*b + (k:Int)*((k:Int)-1)*c
  induction k with
  | zero => simp
  | succ k ih =>
    have hblock := block_arithmetic h hf ht k
    have hinc := over_block s f hd (t+k*P) P
    have he : t+(k+1)*P=t+k*P+P := by rw [Nat.add_mul,Nat.one_mul,Nat.add_assoc]
    rw [he,Int.natCast_succ]
    change block s f (t+k*P) P = b+(k:Int)*c at hblock
    have p₁ : 2*((k:Int)+1)*b=2*(k:Int)*b+2*b := by
      rw [Int.mul_add,Int.mul_one,Int.add_mul]
    have p₂ : ((k:Int)+1)*((k:Int)+1-1)*c=(k:Int)*((k:Int)-1)*c+2*((k:Int)*c) := by
      rw [Int.add_sub_cancel,Int.add_mul,Int.one_mul,Int.add_mul,Int.mul_sub,Int.mul_one,Int.sub_mul]
      omega
    rw [p₁,p₂]
    omega

#print axioms step_moment
#print axioms over_block
#print axioms block_shift
#print axioms second_difference
#print axioms second_difference_growth
#print axioms standard_second_difference
#print axioms direction_strictly_convex
#print axioms block_arithmetic
#print axioms moment_quadratic

def count (s : FiniteState) (n : Nat) : Int := ((s.run n).black.length : Int)

theorem count_eq_moment (s : FiniteState) (n : Nat) :
    count s n = moment s (fun _ => 1) n := by
  unfold count moment value
  generalize (s.run n).black = b
  induction b with
  | nil => rfl
  | cons x xs ih => simp only [List.length_cons,Int.natCast_succ,List.map_cons,List.sum_cons,← ih]; omega

theorem block_ones (s : FiniteState) (t P : Nat) :
    block s (fun _ => 1) t P = wordGrowthInt P (fun i => readColor s.toState (t+i)) := by
  rw [wordGrowthInt_eq_sum_turnSign]
  simp only [block,impulse,Int.mul_one]

theorem count_periods {s : FiniteState} (hd : s.black.Nodup) {T P : Nat} {v : Point}
    (h : HighwayFrom s.toState T P v) {t : Nat} (ht : T≤t) (k : Nat) :
    count s (t+k*P) = count s t +
      (k:Int)*wordGrowthInt P (fun i => readColor s.toState (T+i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : t+(k+1)*P=t+k*P+P := by rw [Nat.add_mul,Nat.one_mul,Nat.add_assoc]
    have hinc := over_block s (fun _=>1) hd (t+k*P) P
    rw [← count_eq_moment,← count_eq_moment,block_ones,growth_from_tail_start h (by omega)] at hinc
    rw [he,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

theorem head_periods {s : FiniteState} {T P : Nat} {v : Point}
    (h : HighwayFrom s.toState T P v) {f : Point → Int}
    (hf : ∀ p q : Point, f (addPoint p q)=f p+f q) {t : Nat} (ht : T≤t) (k : Nat) :
    f (run s.toState (t+k*P)).pos = f (run s.toState t).pos+(k:Int)*f v := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : t+(k+1)*P=t+k*P+P := by rw [Nat.add_mul,Nat.one_mul,Nat.add_assoc]
    have hp := (h (t+k*P) (by omega)).1
    change (run s.toState (t+k*P+P)).pos = addPoint (run s.toState (t+k*P)).pos v at hp
    rw [he,hp,hf,ih,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_assoc]

def centerError (s : FiniteState) (f : Point → Int) (n : Nat) : Int :=
  2*moment s f n-count s n*f (run s.toState n).pos

/-- The difference between twice the moment and the black population times
the ant's coordinate grows only linearly at a fixed period phase. -/
theorem center_affine {s : FiniteState} (hd : s.black.Nodup) {T P : Nat} {v : Point}
    (h : HighwayFrom s.toState T P v) {f : Point → Int}
    (hf : ∀ p q : Point, f (addPoint p q)=f p+f q) {t : Nat} (ht : T≤t) (k : Nat) :
    centerError s f (t+k*P) = centerError s f t + (k:Int)*(
      2*block s f t P - count s t*f v -
        wordGrowthInt P (fun i => readColor s.toState (T+i))*(f (run s.toState t).pos+f v)) := by
  have hm := moment_quadratic hd h hf ht k
  have hm' : 2*moment s f (t+k*P) = 2*moment s f t +
      (2*(k:Int)*block s f t P +
      (k:Int)*((k:Int)-1)*(wordGrowthInt P (fun i => readColor s.toState (T+i)))*f v) := by
    simp only [Int.mul_assoc] at hm ⊢
    omega
  unfold centerError
  rw [hm',count_periods hd h ht,head_periods h hf ht]
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_one]
  simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  omega

#print axioms count_periods
#print axioms head_periods
#print axioms center_affine

def centerSlope (s : FiniteState) (f : Point → Int) (T P t : Nat) (v : Point) : Int :=
  2*block s f t P - count s t*f v -
    wordGrowthInt P (fun i => readColor s.toState (T+i))*(f (run s.toState t).pos+f v)

def phaseBound (s : FiniteState) (f : Point → Int) (T P t : Nat) (v : Point) : Nat :=
  (centerError s f t).natAbs+(centerSlope s f T P t v).natAbs

theorem fixed_phase_bound {s : FiniteState} (hd : s.black.Nodup) {T P : Nat} {v : Point}
    (h : HighwayFrom s.toState T P v) (hp : 0<P) {f : Point → Int}
    (hf : ∀ p q : Point, f (addPoint p q)=f p+f q) {t : Nat} (ht : T≤t) {k : Nat} (hk : 0<k) :
    (centerError s f (t+k*P)).natAbs ≤ phaseBound s f T P t v * (s.run (t+k*P)).black.length := by
  have hc := count_periods hd h ht k
  have hg : (1:Int) ≤ wordGrowthInt P (fun i => readColor s.toState (T+i)) := by
    rw [(periodic_tail_consistent_at_start s.finiteSupport hp h).growth_eq_turn_balance]
    have := periodic_tail_eight_le_growth s.finiteSupport hp h
    omega
  have hgk := Int.mul_le_mul_of_nonneg_left hg (show (0:Int)≤k by omega)
  have hnk : k≤(s.run (t+k*P)).black.length := by
    unfold count at hc
    rw [Int.mul_one] at hgk
    omega
  have ha := center_affine hd h hf ht k
  change centerError s f (t+k*P) =
    centerError s f t+(k:Int)*centerSlope s f T P t v at ha
  rw [ha]
  apply Nat.le_trans (Int.natAbs_add_le _ _)
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  unfold phaseBound
  rw [Nat.add_mul,Nat.mul_comm k]
  apply Nat.add_le_add
  · have h1 : 1≤(s.run (t+k*P)).black.length := by omega
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (centerError s f t).natAbs h1
  · exact Nat.mul_le_mul_left (centerSlope s f T P t v).natAbs hnk

private theorem finite_bound (f : Nat → Nat) (N : Nat) :
    ∃ C, ∀ i<N, f i≤C := by
  induction N with
  | zero => exact ⟨0,fun i hi => (by omega : False).elim⟩
  | succ N ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨max C (f N),fun i hi => ?_⟩
    by_cases he : i=N
    · subst i
      exact Nat.le_max_right _ _
    · exact Nat.le_trans (hC i (by omega)) (Nat.le_max_left _ _)

/-- Once a translating period has elapsed, the coordinate of the black
centroid is within a fixed bounded distance of half the ant coordinate.
This integer version multiplies by the black population, avoiding reals. -/
theorem centroid_half_head {s : FiniteState} (hd : s.black.Nodup) {T P : Nat} {v : Point}
    (h : HighwayFrom s.toState T P v) (hp : 0<P) {f : Point → Int}
    (hf : ∀ p q : Point, f (addPoint p q)=f p+f q) :
    ∃ C : Nat, ∀ n≥T+P, (centerError s f n).natAbs ≤ C*(s.run n).black.length := by
  obtain ⟨C,hC⟩ := finite_bound (fun i => phaseBound s f T P (T+i) v) P
  refine ⟨C,fun n hn => ?_⟩
  let u := n-T
  let i := u%P
  let k := u/P
  have hu : P≤u := by dsimp [u]; omega
  have he : P*k+i = u := Nat.div_add_mod u P
  have hk : 0<k := Nat.div_pos hu hp
  have hn' : T+i+k*P=n := by rw [Nat.mul_comm k]; dsimp [u] at he; omega
  have hi : i<P := Nat.mod_lt _ hp
  have hb := fixed_phase_bound hd h hp hf (t:=T+i) (by omega) hk
  rw [hn'] at hb
  exact Nat.le_trans hb (Nat.mul_le_mul_right _ (hC i hi))

#print axioms fixed_phase_bound
#print axioms centroid_half_head

end LangtonsAnt.BlackMoment
