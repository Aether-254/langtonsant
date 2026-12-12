import BlackMoment
import PassageUpperSpeed

namespace LangtonsAnt.BlackMoment

open FinitePassage DiagonalStrip

def Subquadratic (m : Nat → Int) : Prop :=
  ∀ D : Nat, ∃ U : Nat, ∀ n≥U, D*(m n).natAbs ≤ n*n

private theorem black_source (s : FiniteState) (n : Nat) (p : Point)
    (h : p∈(s.run n).black) : p∈s.black ∨ ∃ i<n, (s.run i).pos=p := by
  induction n with
  | zero => exact .inl h
  | succ n ih =>
    change p ∈ toggleCells (s.run n).black (s.run n).pos at h
    unfold toggleCells at h
    split at h
    · rcases ih (List.mem_filter.mp h).1 with he|⟨i,hi,hp⟩
      · exact .inl he
      · exact .inr ⟨i,by omega,hp⟩
    · rcases List.mem_cons.mp h with he|he
      · exact .inr ⟨n,by omega,he.symm⟩
      · rcases ih he with h'|⟨i,hi,hp⟩
        · exact .inl h'
        · exact .inr ⟨i,by omega,hp⟩

private theorem count_le (s : FiniteState) (n : Nat) :
    (s.run n).black.length ≤ s.black.length+n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    change (toggleCells (s.run n).black (s.run n).pos).length ≤ _
    unfold toggleCells
    split
    · have := List.length_filter_le (fun x => x != (s.run n).pos) (s.run n).black
      omega
    · simp only [List.length_cons]
      omega

private theorem bound_finite_list (xs : List Point) (f : Point → Nat) :
    ∃ C, ∀ p∈xs, f p≤C := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons q qs ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨max C (f q),?_⟩
    intro p hp
    rcases List.mem_cons.1 hp with he|he
    · subst p
      exact Nat.le_max_right _ _
    · exact Nat.le_trans (hC p he) (Nat.le_max_left _ _)

private theorem bound_finite_times (f : Nat → Nat) (N : Nat) :
    ∃ C, ∀ j<N, f j≤C := by
  induction N with
  | zero => exact ⟨0,fun j hj => (by omega : False).elim⟩
  | succ N ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨max C (f N),fun i hi => ?_⟩
    by_cases he : i=N
    · subst i
      exact Nat.le_max_right _ _
    · exact Nat.le_trans (hC i (by omega)) (Nat.le_max_left _ _)

private theorem value_scale (b : List Point) (f : Point → Int) (d : Int) :
    value (fun p => d*f p) b = d*value f b := by
  induction b with
  | nil => simp [value]
  | cons p ps ih =>
    simpa only [value,List.map_cons,List.sum_cons,Int.mul_add] using
      congrArg (fun x : Int => d*f p+x) ih

private theorem value_bound (b : List Point) (f : Point → Int) (R : Nat)
    (h : ∀ p∈b, (f p).natAbs≤R) : (value f b).natAbs ≤ b.length*R := by
  induction b with
  | nil => simp [value]
  | cons p ps ih =>
    have h₁ := h p (List.mem_cons.2 (.inl rfl))
    have h₂ := ih (fun p' hp' => h p' (List.mem_cons.2 (.inr hp')))
    simp only [value,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    exact Nat.le_trans (Int.natAbs_add_le _ _) (by omega)

theorem mean_sublinear_of_nonperiodic
    (s : FiniteState) (f : Point → Int) (hf : ∀ p, (f p).natAbs≤driftL1 p)
    (h : ¬PeriodicTail s.toState) :
    ∀ D : Nat, ∃ U : Nat, ∀ n≥U, D*(moment s f n).natAbs ≤ n*(s.run n).black.length := by
  intro D
  obtain ⟨B,hB⟩ := (sublinear_iff_nonperiodic s.finiteSupport).2 h D
  obtain ⟨P,hP⟩ := bound_finite_times (fun j => D*radius s.toState j) B
  obtain ⟨Q,hQ⟩ := bound_finite_list s.black (fun p => D*(f p).natAbs)
  refine ⟨P+Q+s.black.length,fun n hn => ?_⟩
  have hsites (p : Point) (hp : p∈(s.run n).black) : D*(f p).natAbs≤n := by
    rcases black_source s n p hp with he|⟨i,hi,hei⟩
    · exact Nat.le_trans (hQ p he) (by omega)
    · have hpos : (run s.toState i).pos=p := by rw [← FiniteState.toState_run]; exact hei
      have hm := Nat.mul_le_mul_left D (hf p)
      have hr : driftL1 p=radius s.toState i := by simp [radius,hpos]
      rw [hr] at hm
      by_cases hsmall : i<B
      · exact Nat.le_trans hm (Nat.le_trans (hP i hsmall) (by omega))
      · exact Nat.le_trans hm (Nat.le_trans (hB i (by omega)) (by omega))
  have hg := value_bound (s.run n).black (fun p => (D:Int)*f p) n
    (fun p hp => by simpa only [Int.natAbs_mul,Int.natAbs_natCast] using hsites p hp)
  rw [value_scale,Int.natAbs_mul,Int.natAbs_natCast] at hg
  simpa only [moment,Nat.mul_comm n] using hg

theorem subquadratic_of_nonperiodic
    (s : FiniteState) (f : Point → Int) (hf : ∀ p, (f p).natAbs≤driftL1 p)
    (h : ¬PeriodicTail s.toState) : Subquadratic (moment s f) := by
  intro D
  obtain ⟨U,hU⟩ := mean_sublinear_of_nonperiodic s f hf h (2*D)
  refine ⟨U+s.black.length,fun n hn => ?_⟩
  have hg := hU n (by omega)
  have hnl : (s.run n).black.length≤2*n := by
    have := count_le s n
    omega
  have hnn := Nat.le_trans hg (Nat.mul_le_mul_left n hnl)
  rw [Nat.mul_assoc 2 D _,Nat.mul_left_comm n 2 n] at hnn
  omega

#print axioms mean_sublinear_of_nonperiodic
#print axioms subquadratic_of_nonperiodic

theorem not_subquadratic_of_translation {s : FiniteState} (hd : s.black.Nodup) {T P : Nat} {v : Point}
    (h : HighwayFrom s.toState T P v) (hp : 0<P) {f : Point → Int}
    (hf : ∀ p q : Point, f (addPoint p q)=f p+f q) (hd' : f v≠0) :
    ¬Subquadratic (moment s f) := by
  intro hn
  let c := wordGrowthInt P (fun i => readColor s.toState (T+i))*f v
  let a := 2*moment s f T
  let b := 2*block s f T P-c
  let z := (T+P)*(T+P)
  have hz : 0<z := Nat.mul_pos (by omega) (by omega)
  obtain ⟨U,hU⟩ := hn (z*8)
  let k := U+4*(a.natAbs+b.natAbs+1)
  have hk : 0<k := by dsimp [k]; omega
  let n := T+k*P
  have hkP : k≤k*P := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left k (show 1≤P by omega)
  have hUn : U≤n := by dsimp [n,k] at *; omega
  have hnle : n ≤ (T+P)*k := by
    have hTk : T≤T*k := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left T (show 1≤k by omega)
    change T+k*P ≤ (T+P)*k
    calc
      _ ≤ T*k+k*P := Nat.add_le_add_right hTk _
      _ = T*k+P*k := congrArg (fun p : Nat => T*k+p) (Nat.mul_comm k P)
      _ = _ := (Nat.add_mul T P k).symm
  have hsq := Nat.mul_le_mul hnle hnle
  have hs := hU n hUn
  have hm : 8*(moment s f n).natAbs ≤ k*k := by
    apply (Nat.mul_le_mul_left_iff hz).1
    rw [← Nat.mul_assoc]
    have hs' := Nat.le_trans hs hsq
    simpa only [z,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hs'
  have hG : 8 ≤ wordGrowth P (fun i => readColor s.toState (T+i)) :=
    periodic_tail_eight_le_growth s.finiteSupport hp h
  have hc : c ≠ 0 := by
    unfold c
    rw [(periodic_tail_consistent_at_start s.finiteSupport hp h).growth_eq_turn_balance]
    exact Int.mul_ne_zero (by omega) hd'
  have hC : 1≤c.natAbs := by omega
  have hquad := moment_quadratic hd h hf (t:=T) (Nat.le_refl _) k
  have he : (k:Int)*(k:Int)*c=2*moment s f n-(a+(k:Int)*b) := by
    change 2*(moment s f n-moment s f T) =
      2*(k:Int)*block s f T P + (k:Int)*((k:Int)-1)*c at hquad
    unfold a b
    simp only [Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at hquad ⊢
    omega
  have hb1 : k*k ≤ 2*(moment s f n).natAbs+(a+(k:Int)*b).natAbs := by
    have hc' : k*k ≤ (k*k)*c.natAbs := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (k*k) hC
    have ht := Int.natAbs_add_le (2*moment s f n) (-(a+(k:Int)*b))
    change (2*moment s f n-(a+(k:Int)*b)).natAbs ≤ _ at ht
    rw [← he] at ht
    simp only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_neg] at ht
    exact Nat.le_trans hc' ht
  have hr := Int.natAbs_add_le a ((k:Int)*b)
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at hr
  have ha' : a.natAbs ≤ k*a.natAbs := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right a.natAbs (show 1≤k by omega)
  have hab : (a+(k:Int)*b).natAbs ≤ k*(a.natAbs+b.natAbs) := by
    rw [Nat.mul_add]
    omega
  have hh : 4*(a+(k:Int)*b).natAbs ≤ k*k := by
    have hl := Nat.mul_le_mul_left 4 hab
    have hk' : 4*(a.natAbs+b.natAbs) ≤ k := by dsimp [k]; omega
    have hu := Nat.mul_le_mul_left k hk'
    rw [Nat.mul_left_comm] at hl
    exact Nat.le_trans hl hu
  have ht : 4*(k*k) ≤ 4*(2*(moment s f n).natAbs+(a+(k:Int)*b).natAbs) :=
    Nat.mul_le_mul_left 4 hb1
  have hnorm (m r : Nat) : 4*(2*m+r)=8*m+4*r := by
    rw [Nat.mul_add,← Nat.mul_assoc]
  rw [hnorm] at ht
  have hPos : 0<k*k := Nat.mul_pos hk hk
  omega

theorem subquadratic_iff_nonperiodic (s : FiniteState) (hd : s.black.Nodup) :
    (Subquadratic (moment s Prod.fst) ∧ Subquadratic (moment s Prod.snd)) ↔ ¬PeriodicTail s.toState := by
  constructor
  · rintro ⟨hx,hy⟩ ⟨T,P,v,hp,h⟩
    have hv := h.drift_ne_zero hp
    by_cases h0 : v.1=0
    · exact not_subquadratic_of_translation hd h hp (f:=Prod.snd) (fun _ _ => rfl)
        (fun h1 => hv (Prod.ext h0 h1)) hy
    · exact not_subquadratic_of_translation hd h hp (f:=Prod.fst) (fun _ _ => rfl) h0 hx
  · intro h
    exact ⟨subquadratic_of_nonperiodic s Prod.fst (fun p => by unfold driftL1; omega) h,
      subquadratic_of_nonperiodic s Prod.snd (fun p => by unfold driftL1; omega) h⟩

#print axioms not_subquadratic_of_translation
#print axioms subquadratic_iff_nonperiodic

def PositiveUpperMoment (m : Nat → Int) : Prop :=
  ∃ D : Nat, ∀ U : Nat, ∃ n≥U, n*n < D*(m n).natAbs

theorem positive_iff_not_subquadratic (m : Nat → Int) :
    PositiveUpperMoment m ↔ ¬Subquadratic m := by
  constructor
  · rintro ⟨D,hD⟩ h
    obtain ⟨U,hU⟩ := h D
    obtain ⟨n,hn,hgt⟩ := hD U
    have := hU n hn
    omega
  · intro h
    unfold Subquadratic at h
    obtain ⟨D,hD⟩ := Classical.not_forall.mp h
    refine ⟨D,fun U => ?_⟩
    have hU : ¬∀ n≥U, D*(m n).natAbs ≤ n*n := fun hU => hD ⟨U,hU⟩
    obtain ⟨n,hn⟩ := Classical.not_forall.mp hU
    have he : n≥U := Classical.byContradiction fun hn' => hn (fun hu => (hn' hu).elim)
    exact ⟨n,he,by have : ¬ D*(m n).natAbs ≤ n*n := fun hle => hn (fun _ => hle); omega⟩

/-- An observable that separates periodic and nonperiodic finite-support
orbits: at least one coordinate first moment must have nonzero quadratic
upper growth for a tail to translate. -/
theorem periodic_iff_quadratic_moment (s : FiniteState) (hd : s.black.Nodup) :
    PeriodicTail s.toState ↔ PositiveUpperMoment (moment s Prod.fst) ∨
      PositiveUpperMoment (moment s Prod.snd) := by
  rw [positive_iff_not_subquadratic,positive_iff_not_subquadratic]
  constructor
  · intro h
    by_cases hx : Subquadratic (moment s Prod.fst)
    · refine .inr fun hy => ?_
      exact ((subquadratic_iff_nonperiodic s hd).1 ⟨hx,hy⟩) h
    · exact .inl hx
  · intro h
    apply Classical.byContradiction
    intro hp
    have he := (subquadratic_iff_nonperiodic s hd).2 hp
    cases h with
    | inl hx => exact hx he.1
    | inr hy => exact hy he.2

#print axioms positive_iff_not_subquadratic
#print axioms periodic_iff_quadratic_moment

end LangtonsAnt.BlackMoment
