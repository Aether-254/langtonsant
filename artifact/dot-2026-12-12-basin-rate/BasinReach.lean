import BasinLabels

/-!
# Moving to a clean representative of any column

Take P>0 and an eastward period vector v from time zero. To avoid
the finite transient before the rank-zero formula applies, shift the
column by whole multiples of the displacement until it lies beyond
all earlier positions, as well as the initial support.
-/
namespace LangtonsAnt.Basin

variable {s : State} {P T : Nat} {v : Point} {c : Int}

theorem prefix_bound (s : State) (n : Nat) : (run s n).pos.1≤s.pos.1+n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [run_succ,step]
    dsimp only
    cases turn ((run s n).board (run s n).pos) (run s n).dir <;> simp only [move] <;> omega

theorem step_bound (h : HighwayFrom s 0 P v) (hv : 0<v.1) (n : Nat) :
    s.pos.1+n≤(run s (P*n)).pos.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,(h _ (Nat.zero_le _)).1]
    dsimp only
    omega

theorem select (Z : Int) (hv : 0<v.1) (hc : 0≤c) (hc' : c<v.1) :
    ∃ X, Z≤X ∧ X%v.1=c := by
  let k := (Z-c).toNat
  have hk : Z-c≤(k:Int) := by unfold k;omega
  have hm' := Int.mul_le_mul_of_nonneg_left (by omega : 1≤v.1) (Int.natCast_nonneg k)
  rw [Int.mul_one] at hm'
  exact ⟨c+k*v.1,by omega,by rw [Int.add_mul_emod_self_right,Int.emod_eq_of_lt hc hc']⟩

theorem full_column (hf : FiniteSupport s.board) (h : HighwayFrom s 0 P v)
    (hp : 0<P) (hv : 0<v.1) (hc : 0≤c) (hc' : c<v.1) :
    ∃ X N, X%v.1=c ∧ s.pos.1<X ∧ Clear s X ∧ X+9≤(run s N).pos.1 ∧
      ∀ y, Hit s N X y → phaseLabel v (X,y)∈labels s P v := by
  obtain ⟨A,ha,hw⟩ := DiagonalStrip.fresh_east_cut hf
  obtain ⟨X,hx,hm⟩ := select (A+(2*P*P:Nat)) hv hc hc'
  let k := (X+9-s.pos.1).toNat
  refine ⟨X,P*k,hm,by omega,fun p hp => hw p (by omega),?_,?_⟩
  · have := step_bound h hv k
    unfold k at *
    omega
  · intro y hy
    apply first_at h hp _ hy
    intro i hi
    have := prefix_bound s i
    omega

theorem six_residue (hf : FiniteSupport s.board) (h : HighwayFrom s 0 P v)
    (hp : 0<P) (hv : 0<v.1) (hc : 0≤c) (hc' : c<v.1) :
    6≤bill (labels s P v) c := by
  obtain ⟨X,N,hm,hs,hw,he,hq⟩ := full_column hf h hp hv hc hc'
  obtain ⟨ys,hn,hl,hh⟩ := six hs hw he
  have heq : (ys.map fun y => v.1*y-v.2*X).length=6 := by rw [List.length_map,hl]
  rw [←heq]
  apply at_least _ _ (distinct hv X ys hn)
  intro a ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
  simpa only [phaseLabel,hm] using hq y (hh _ hy)

theorem six_east (hf : FiniteSupport s.board) (h : HighwayFrom s 0 P v)
    (hp : 0<P) (hv : 0<v.1) :
    6*v.1.natAbs≤(rankZeroReps P (readColor s)).length := by
  have hh : 6*v.1.natAbs≤(labels s P v).length := by
    apply accumulate 0
    intro c hc hc'
    exact six_residue hf h hp hv hc (by omega)
  simpa only [labels,List.length_map] using hh

end LangtonsAnt.Basin
