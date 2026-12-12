import BlackMoment

namespace LangtonsAnt.BlackMoment

def weighted (f : Point → Int) (p : Point) : Int := checkerSign p*f p

private theorem sums_add (xs : List Nat) (a b : Nat→Int) :
    (xs.map (fun i => a i+b i)).sum=(xs.map a).sum+(xs.map b).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem sums_mul (xs : List Nat) (a : Nat→Int) (c : Int) :
    (xs.map (fun i => a i*c)).sum=(xs.map a).sum*c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,Int.add_mul]

theorem checker_add_of_even (v p : Point) (h : (v.1+v.2)%2=0) :
    checkerSign (addPoint p v)=checkerSign p := by
  unfold checkerSign
  change (if (p.1+v.1+(p.2+v.2))%2=0 then 1 else -1)=_
  rw [show (p.1+v.1+(p.2+v.2))%2=(p.1+p.2)%2 by omega]

private theorem checker_even {s : FiniteState} {T P : Nat} {v : Point}
    (h : HighwayFrom s.toState T P v) : (v.1+v.2)%2=0 := by
  obtain ⟨hpos,hdir⟩ := h T (Nat.le_refl _)
  have hpar := (axisParity_run s.toState (T+P)).trans (axisParity_run s.toState T).symm
  unfold axisParity weight at hpar
  rw [hpos,hdir] at hpar
  simp only at hpar
  omega

def checkerRead (s : FiniteState) (n : Nat) : Bool :=
  readColor s.toState n != decide (checkerSign (run s.toState n).pos = -1)

theorem checker_impulse (s : FiniteState) (n : Nat) :
    impulse s checkerSign n = turnSign (checkerRead s n) := by
  unfold checkerRead impulse
  rcases checkerSign_eq_one_or_neg_one (run s.toState n).pos with he|he <;>
    cases hw : readColor s.toState n <;> simp [he,turnSign]

theorem checker_period {s : FiniteState} {T P : Nat} {v : Point}
    (h : HighwayFrom s.toState T P v) {n : Nat} (hn : T≤n) :
    checkerRead s (n+P)=checkerRead s n := by
  have hpos := (h n hn).1
  change (run s.toState (n+P)).pos=addPoint (run s.toState n).pos v at hpos
  unfold checkerRead
  rw [h.reads_periodic hn,hpos,checker_add_of_even _ _ (checker_even h)]

theorem checker_block {s : FiniteState} {t P : Nat} :
    block s checkerSign t P = wordGrowthInt P (fun i => checkerRead s (t+i)) := by
  rw [wordGrowthInt_eq_sum_turnSign]
  simp only [block,checker_impulse]

theorem checker_phase {s : FiniteState} {T P : Nat} {v : Point}
    (h : HighwayFrom s.toState T P v) {t : Nat} (ht : T≤t) :
    block s checkerSign t P = block s checkerSign T P := by
  rw [checker_block,checker_block]
  have hm (i : Nat) : checkerRead s (T+(i+P))=checkerRead s (T+i) := by
    rw [← Nat.add_assoc]
    exact checker_period h (by omega)
  simpa only [← Nat.add_assoc,show T+(t-T)=t by omega] using
    wordGrowthInt_shift_periodic (w:=fun i => checkerRead s (T+i)) hm (t-T)

theorem weighted_block_shift {s : FiniteState} {T P : Nat} {v : Point}
    (h : HighwayFrom s.toState T P v) {f : Point→Int}
    (hf : ∀ p q, f (addPoint p q)=f p+f q) {t : Nat} (ht : T≤t) :
    block s (weighted f) (t+P) P = block s (weighted f) t P+
      block s checkerSign T P*f v := by
  have stepShift (i : Nat) : impulse s (weighted f) (t+P+i) =
      impulse s (weighted f) (t+i)+impulse s checkerSign (t+i)*f v := by
    have he := (h (t+i) (by omega)).1
    change (run s.toState (t+i+P)).pos=addPoint (run s.toState (t+i)).pos v at he
    unfold impulse weighted
    rw [show t+P+i=t+i+P by omega,h.reads_periodic (by omega),he,checker_add_of_even _ _ (checker_even h),hf]
    simp only [Int.mul_add,Int.mul_assoc]
  rw [← checker_phase h ht]
  unfold block
  rw [show (List.range P).map (fun i => impulse s (weighted f) (t+P+i)) =
      (List.range P).map (fun i => impulse s (weighted f) (t+i)+impulse s checkerSign (t+i)*f v)
      from List.map_congr_left (fun i _ => stepShift i)]
  rw [sums_add,sums_mul]

theorem weighted_second_difference {s : FiniteState} (hd : s.black.Nodup) {T P : Nat} {v : Point}
    (h : HighwayFrom s.toState T P v) {f : Point→Int}
    (hf : ∀ p q, f (addPoint p q)=f p+f q) {t : Nat} (ht : T≤t) :
    moment s (weighted f) (t+P+P)+moment s (weighted f) t
      -2*moment s (weighted f) (t+P) = block s checkerSign T P*f v := by
  have h₁ := over_block s (weighted f) hd t P
  have h₂ := over_block s (weighted f) hd (t+P) P
  have h₃ := weighted_block_shift h hf ht
  omega

def phaseSign (i : Nat) : Int := if i%2=0 then 1 else -1

private theorem phaseSign_step (i : Nat) : phaseSign (i+1) = -phaseSign i := by
  by_cases he : i%2=0
  · have hd : (i+1)%2≠0 := by omega
    simp [phaseSign,he,hd]
  · have hd : (i+1)%2=0 := by omega
    simp [phaseSign,he,hd]

theorem orbit_checkerSign (s : State) (t i : Nat) :
    checkerSign (run s (t+i)).pos = checkerSign (run s t).pos * phaseSign i := by
  induction i with
  | zero => simp [phaseSign]
  | succ i ih =>
    have he : (run s (t+(i+1))).pos = move (run s (t+i)).pos (step (run s (t+i))).dir := rfl
    rw [he,checkerSign_move,ih,phaseSign_step,Int.mul_neg]

theorem checker_standard {s : FiniteState} {T : Nat} {v : Point}
    (h : StandardHighwayFrom s.toState T v) :
    block s checkerSign T 104 = 4 * checkerSign (run s.toState T).pos := by
  have hg : ((List.range 104).map (fun i => turnSign (certifiedColor i)*phaseSign i)).sum = 4 := by decide +kernel
  have hh (i : Nat) : impulse s checkerSign (T+i) =
      (turnSign (certifiedColor i)*phaseSign i)*checkerSign (run s.toState T).pos := by
    unfold impulse
    rw [h.2 i,standardColor_eq_certifiedColor,orbit_checkerSign]
    ac_rfl
  unfold block
  rw [show (List.range 104).map (fun i => impulse s checkerSign (T+i))=
      (List.range 104).map (fun i => (turnSign (certifiedColor i)*phaseSign i)*checkerSign (run s.toState T).pos)
      from List.map_congr_left (fun i _ => hh i),sums_mul,hg]

theorem weighted_standard_second_difference {s : FiniteState} (hd : s.black.Nodup) {T : Nat} {v : Point}
    (h : StandardHighwayFrom s.toState T v) {f : Point→Int}
    (hf : ∀ p q, f (addPoint p q)=f p+f q) {t : Nat} (ht : T≤t) :
    moment s (weighted f) (t+104+104)+moment s (weighted f) t
      -2*moment s (weighted f) (t+104) = (4 * checkerSign (run s.toState T).pos)*f v := by
  rw [weighted_second_difference hd h.1 hf ht,checker_standard h]

#print axioms checker_period
#print axioms checker_phase
#print axioms weighted_second_difference
#print axioms checker_standard
#print axioms weighted_standard_second_difference

def classFun (eps : Int) (p : Point) : Int := if checkerSign p=eps then 1 else 0

def population (s : FiniteState) (eps : Int) (n : Nat) : Int :=
  moment s (classFun eps) n

private theorem class_cell (eps : Int) (heps : eps=1 ∨ eps=-1) (p : Point) :
    2*classFun eps p=1+eps*checkerSign p := by
  rcases heps with he|he <;> rcases checkerSign_eq_one_or_neg_one p with hχ|hχ <;>
    simp [classFun,he,hχ]

private theorem class_value (eps : Int) (heps : eps=1 ∨ eps=-1) (ls : List Point) :
    2*value (classFun eps) ls = value (fun _ => 1) ls+eps*value checkerSign ls := by
  induction ls with
  | nil => simp [value]
  | cons p ps ih =>
    have h := class_cell eps heps p
    simp only [value,List.map_cons,List.sum_cons,Int.mul_add] at ih ⊢
    omega

theorem population_split (s : FiniteState) (eps : Int) (heps : eps=1 ∨ eps=-1) (n : Nat) :
    2*population s eps n = count s n+eps*moment s checkerSign n := by
  rw [count_eq_moment]
  exact class_value eps heps (s.run n).black

theorem standard_checker_populations {s : FiniteState} (hd : s.black.Nodup) {T : Nat} {v : Point}
    (h : StandardHighwayFrom s.toState T v) {t : Nat} (ht : T≤t) :
    let eps := checkerSign (run s.toState T).pos
    population s eps (t+104)-population s eps t=8 ∧
      population s (-eps) (t+104)-population s (-eps) t=4 := by
  let eps := checkerSign (run s.toState T).pos
  have heps : eps=1 ∨ eps=-1 := checkerSign_eq_one_or_neg_one _
  have hb := count_periods hd h.1 ht 1
  have hg : wordGrowthInt 104 (fun i => readColor s.toState (T+i)) = 12 := by
    rw [show (fun i => readColor s.toState (T+i))=certifiedColor from
      funext (fun i => (h.2 i).trans (standardColor_eq_certifiedColor i))]
    exact standard_word_growthInt
  simp only [Nat.one_mul,Int.natCast_one,Int.one_mul,hg] at hb
  have hs := over_block s checkerSign hd t 104
  rw [checker_phase h.1 ht,checker_standard h] at hs
  change moment s checkerSign (t+104)-moment s checkerSign t =4*eps at hs
  have hNeg : (-eps)=1 ∨ (-eps)=-1 := by omega
  have hp₁ := population_split s eps heps t
  have hp₂ := population_split s eps heps (t+104)
  have hn₁ := population_split s (-eps) hNeg t
  have hn₂ := population_split s (-eps) hNeg (t+104)
  change population s eps (t+104)-population s eps t=8 ∧
      population s (-eps) (t+104)-population s (-eps) t=4
  rcases heps with he|he <;>
    simp only [he,Int.one_mul,Int.neg_mul,Int.neg_neg] at hs hp₁ hp₂ hn₁ hn₂ ⊢ <;>
    omega

#print axioms population_split
#print axioms standard_checker_populations

end LangtonsAnt.BlackMoment
