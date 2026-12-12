import StripFourExact
import StripFourEnd
import AxisTenSpeed

namespace LangtonsAnt.StripFour

theorem capacity_le_34 (H : Nat) : capacity H ≤ 34*H := by
  by_cases h : 13≤H
  · rw [capacity_tall h]
    omega
  · have hs : ∀ k : Fin 13, capacity k.val≤34*k.val := by decide +kernel
    exact hs ⟨H,by omega⟩

/-- With a lower transverse bound, the running longitudinal record
has a linear lower speed. This is not a lower bound on the endpoint. -/
theorem rise_by_exact_dwell {s : State} {X B : Int} (hb : Forever X s)
    (hB : ∀ i, B≤(run s i).pos.2) (H : Nat) :
    ∃ i, i≤capacity H ∧ B+(H:Int)≤(run s i).pos.2 := by
  obtain ⟨i,hi,h⟩ := escape_exact s X B H
  have hx := hb i
  have hy := hB i
  exact ⟨i,hi,by omega⟩

private theorem step_y (s : State) : s.pos.2-1≤(step s).pos.2 ∧ (step s).pos.2≤s.pos.2+1 := by
  change s.pos.2-1≤(move s.pos (step s).dir).2 ∧ (move s.pos (step s).dir).2≤s.pos.2+1
  cases (step s).dir <;> simp [move] <;> omega

private theorem small_y (s : State) (n : Nat) :
    s.pos.2-(n:Int)≤(run s n).pos.2 ∧ (run s n).pos.2≤s.pos.2+(n:Int) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := step_y (run s n)
    change (run s n).pos.2-1≤(run s (n+1)).pos.2 ∧ (run s (n+1)).pos.2≤(run s n).pos.2+1 at h
    omega

private theorem phase_box {s : State} {P : Nat} {m : Int}
    (hh : HighwayFrom s 0 P (0,m)) (hp : 0<P) (hm : 0<m) (k : Nat) :
    ∀ i≤k*P, s.pos.2-(P:Int)≤(run s i).pos.2 ∧
      (run s i).pos.2≤s.pos.2+(k:Int)*m+(P:Int) := by
  induction k with
  | zero =>
    intro i hi
    have he : i=0 := by simpa only [Nat.zero_mul,Nat.le_zero] using hi
    subst i
    simp
    omega
  | succ k ih =>
    intro i hi
    by_cases h : P≤i
    · have hib : i-P≤k*P := by rw [Nat.succ_mul] at hi; omega
      have hh' := ih (i-P) hib
      have hp' := congrArg Prod.snd (hh (i-P) (Nat.zero_le _)).1
      change (run s (i-P+P)).pos.2=(run s (i-P)).pos.2+m at hp'
      rw [show i-P+P=i by omega] at hp'
      rw [Int.natCast_succ,Int.add_mul,Int.one_mul]
      omega
    · have hs := small_y s i
      have hz : 0≤((k+1:Nat):Int)*m := Int.mul_nonneg (by omega) (by omega)
      omega

/-- Even on an infinite board, a translating tail wholly contained
in four columns spends at most 34 moves per unit of upward drift. -/
theorem period_le_34_drift {s : State} {T P : Nat} {X m : Int}
    (hh : HighwayFrom s T P (0,m)) (hp : 0<P) (hm : 0<m)
    (hb : ∀ i≥T, X≤(run s i).pos.1 ∧ (run s i).pos.1≤X+3) :
    P≤34*m.toNat := by
  let u := run s T
  have h₀ : HighwayFrom u 0 P (0,m) := by
    intro i _
    simpa only [u,← run_add,Nat.add_assoc] using hh (T+i) (by omega)
  have hforall (i : Nat) : X≤(run u i).pos.1 ∧ (run u i).pos.1≤X+3 := by
    simpa only [u,←run_add] using hb (T+i) (by omega)
  have hmn : ((m.toNat:Nat):Int)=m := by omega
  have one (k : Nat) : k*P+1 ≤ 34*(k*m.toNat+2*P+1) := by
    let H := k*m.toNat+2*P+1
    let B := u.pos.2-(P:Int)
    have hbox (i : Nat) (hi : i<k*P+1) : B≤(run u i).pos.2 ∧ (run u i).pos.2<B+(H:Int) := by
      have he := phase_box h₀ hp hm k i (by omega)
      dsimp [H,B]
      rw [hmn]
      omega
    have hcap := rectangle_max (s:=u) (X:=X) (B:=B) (H:=H) (n:=k*P+1)
      (fun i _ => hforall i) hbox
    exact Nat.le_trans hcap (capacity_le_34 H)
  by_cases hbad : P≤34*m.toNat
  · exact hbad
  · let K := 34*(2*P+1)+1
    have hge : K*(34*m.toNat+1)≤K*P := Nat.mul_le_mul_left K (by omega)
    have hup := one K
    rw [Nat.mul_add,Nat.mul_one] at hge
    have heq (k d g : Nat) : 34*(k*d+g+1)=k*(34*d)+34*(g+1) := by
      grind
    rw [heq] at hup
    omega

#print axioms rise_by_exact_dwell
#print axioms period_le_34_drift

theorem period_le_34_abs_drift {s : State} {T P : Nat} {X : Int} {v : Point}
    (hh : HighwayFrom s T P v) (hp : 0<P)
    (hb : ∀ i≥T, X≤(run s i).pos.1 ∧ (run s i).pos.1≤X+3) :
    v.1=0 ∧ P≤34*v.2.natAbs := by
  have hstep (i : Nat) (hi : T≤i) :
      (run s (i+P)).pos.1=(run s i).pos.1+v.1 := congrArg Prod.fst (hh i hi).1
  have h₁ := hstep T (Nat.le_refl _)
  have h₂ := hstep (T+P) (by omega)
  have h₃ := hstep (T+P+P) (by omega)
  have h₄ := hstep (T+P+P+P) (by omega)
  have he : v.1=0 := by
    have hhead := hb T (Nat.le_refl _)
    have htail := hb (T+P+P+P+P) (by omega)
    omega
  have hne := hh.drift_ne_zero hp
  have hmv : v.2≠0 := fun hz => hne (Prod.ext he hz)
  have hv : v=(0,v.2) := Prod.ext he rfl
  refine ⟨he,?_⟩
  by_cases hm : 0<v.2
  · have hh' : HighwayFrom s T P (0,v.2) := by rw [← hv]; exact hh
    have ha := period_le_34_drift hh' hp hm hb
    have he : v.2.toNat=v.2.natAbs := by omega
    simpa only [he] using ha
  · have hn : 0< -v.2 := by omega
    have hr := hh.rotate .south
    have hr' : HighwayFrom (rotateState .south s) T P (0,-v.2) := by
      rw [hv] at hr
      exact hr
    have hb' (i : Nat) (hi : T≤i) :
        -X-3≤(run (rotateState .south s) i).pos.1 ∧
          (run (rotateState .south s) i).pos.1≤-X-3+3 := by
      rw [rotate_run]
      change -X-3≤ -(run s i).pos.1 ∧ -(run s i).pos.1≤-X-3+3
      have := hb i hi
      omega
    have ha := period_le_34_drift hr' hp hn hb'
    have he : (-v.2).toNat=v.2.natAbs := by omega
    simpa only [he] using ha

#print axioms period_le_34_abs_drift

private theorem north_impossible {s : State} {X : Int} (hf : FiniteSupport s.board)
    (hb : Forever X s) (hy : ∀ i, 0≤(run s i).pos.2) : False := by
  obtain ⟨C,hC⟩ := FreshPieces.Tenth.east_bound (finiteSupport_rotate hf .east)
  obtain ⟨i,hi,he⟩ := rise_by_exact_dwell (B:=0) hb hy (C+1)
  have htime := Nat.le_trans hi (capacity_le_34 (C+1))
  have hc := hC i
  rw [rotate_run] at hc
  change 42*(run s i).pos.2≤(i:Int)+C at hc
  omega

/-- An independent exclusion of four-column confinement using the
exact dwell bound and the 42-clock, rather than a fresh rectangle. -/
theorem finite_support_not_four_columns {s : State} (hf : FiniteSupport s.board) (X : Int) (T : Nat) :
    ¬ (∀ i≥T, X≤(run s i).pos.1 ∧ (run s i).pos.1≤X+3) := by
  intro h
  let u := run s T
  have hForever : Forever X u := by
    intro i
    simpa only [u,←run_add] using h (T+i) (by omega)
  have hfu : FiniteSupport u.board := finiteSupport_run s hf T
  rcases one_end u X hForever with hs|hn
  · obtain ⟨U,hU⟩ := hs 1
    let b := rotateState .south (run u U)
    have hFb : Forever (-X-3) b := by
      intro i
      unfold b
      rw [rotate_run,←run_add]
      change -X-3≤ -(run u (U+i)).pos.1 ∧ -(run u (U+i)).pos.1≤-X-3+3
      have := hForever (U+i)
      omega
    have hYb (i : Nat) : 0≤(run b i).pos.2 := by
      unfold b
      rw [rotate_run,←run_add]
      change 0≤ -(run u (U+i)).pos.2
      have := hU (U+i) (by omega)
      omega
    exact north_impossible (finiteSupport_rotate (finiteSupport_run u hfu U) .south) hFb hYb
  · obtain ⟨U,hU⟩ := hn 0
    have hFb : Forever X (run u U) := by
      intro i
      rw [←run_add]
      exact hForever (U+i)
    have hYb (i : Nat) : 0≤(run (run u U) i).pos.2 := by
      rw [←run_add]
      exact hU (U+i) (by omega)
    exact north_impossible (finiteSupport_run u hfu U) hFb hYb

#print axioms finite_support_not_four_columns

end LangtonsAnt.StripFour
