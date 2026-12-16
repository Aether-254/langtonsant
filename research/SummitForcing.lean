import SummitBounds

/-!
If the normalized width is exactly 16, the two extremal points at
each aligned column are compulsory. This is a dynamical constraint,
not just a restriction on the ratio of the coefficients.
-/
namespace LangtonsAnt.Oblique.Summit
open DiagonalStrip Tilt

/-- At X the two opposite edges are exactly sixteen vertical steps
apart. The ant must actually visit both. -/
def Twins (s : State) (X Y : Int) : Prop :=
  (∃ i, (run s i).pos.1=X ∧ weight (run s i).pos=Y-1) ∧
  (∃ j, (run s j).pos.1=X ∧ weight (run s j).pos=Y+15)

variable {s : State} {U X Y d c L : Int}

theorem Cut.twins (ht : Cut false 1) (hd : 0 < d) (hc : 0 < c)
    (he : EscapesEast s) (hn : ¬EventuallyStandard s)
    (h0 : s.pos.1 < X-7) (hf : ∀ p : Point, X-7 ≤ p.1 → s.board p=false)
    (ha : Y%2=axisParity s) (hl : L ≤ d*(Y-1)+c*X) (hr : d*(Y-1)+c*X < L+c)
    (hs : ∀ t, L ≤ d*weight (run s t).pos + c*(run s t).pos.1 ∧
      d*weight (run s t).pos + c*(run s t).pos.1 ≤ L+16*d) :
    d*(Y-1)+c*X=L ∧ Twins s X Y := by
  have top : ∃ i, X ≤ (run s i).pos.1 ∧ Y+15 ≤ weight (run s i).pos := by
    apply Classical.byContradiction
    intro h
    apply hn
    apply ht (U:=X-1) (by omega) (fun p hp => hf p (by omega)) ha _ _ he
    · intro i hx
      change (run s i).pos.1 ≤ X-1 at hx
      by_cases hv : weight (run s i).pos ≤ Y-1
      · have := (hs i).1
        have := Int.mul_le_mul_of_nonneg_left hv (Int.le_of_lt hd)
        have hm := Int.mul_le_mul_of_nonneg_left hx (Int.le_of_lt hc)
        rw [Int.mul_sub,Int.mul_one] at hm
        omega
      · omega
    · intro i hx
      change X-1+(1:Nat) ≤ (run s i).pos.1 at hx
      by_cases hv : Y+15 ≤ weight (run s i).pos
      · exact (h ⟨i,by omega,hv⟩).elim
      omega
  obtain ⟨j,hx,hy⟩ := top
  have hu := (hs j).2
  have hx' := Int.mul_le_mul_of_nonneg_left hx (Int.le_of_lt hc)
  have hy' := Int.mul_le_mul_of_nonneg_left hy (Int.le_of_lt hd)
  rw [Int.mul_add,Int.mul_comm d 15] at hy'
  rw [Int.mul_sub,Int.mul_one] at hl ⊢
  have hxe : (run s j).pos.1=X := by
    by_cases h : X < (run s j).pos.1
    · have := Int.mul_lt_mul_of_pos_left h hc
      omega
    omega
  have hye : weight (run s j).pos=Y+15 := by
    by_cases h : Y+15 < weight (run s j).pos
    · have hh := Int.mul_lt_mul_of_pos_left h hd
      rw [Int.mul_add,Int.mul_comm d 15] at hh
      omega
    omega
  refine ⟨by omega,?_,j,hxe,hye⟩
  apply Classical.byContradiction
  intro h
  apply hn
  apply ht (U:=X) (by omega) (fun p hp => hf p (by omega)) ha _ _ he
  · intro i hx
    change (run s i).pos.1 ≤ X at hx
    by_cases hv : weight (run s i).pos ≤ Y-1
    · have := (hs i).1
      have hm := Int.mul_le_mul_of_nonneg_left hv (Int.le_of_lt hd)
      rw [Int.mul_sub,Int.mul_one] at hm
      by_cases h' : (run s i).pos.1 < X
      · have := Int.mul_lt_mul_of_pos_left h' hc
        omega
      have heq : (run s i).pos.1=X := by omega
      have hh := (hs i).1
      rw [heq] at hh
      by_cases h' : weight (run s i).pos < Y-1
      · have hp := Int.mul_lt_mul_of_pos_left h' hd
        rw [Int.mul_sub,Int.mul_one] at hp
        omega
      exact (h ⟨i,heq,by omega⟩).elim
    omega
  · intro i hx
    change X+(1:Nat) ≤ (run s i).pos.1 at hx
    by_cases hv : Y+15 ≤ weight (run s i).pos
    · have := (hs i).2
      have := Int.mul_lt_mul_of_pos_left (show X < (run s i).pos.1 by omega) hc
      have hh := Int.mul_le_mul_of_nonneg_left hv (Int.le_of_lt hd)
      rw [Int.mul_add,Int.mul_comm d 15] at hh
      omega
    omega

/-- Chords are unordered in time. The first index names the lower
point, which may be visited before or after the upper point. -/
def Chord (s : State) (a b : Nat) (L : Int) (N : Nat) : Prop :=
  ∃ i j, N ≤ i ∧ N ≤ j ∧ (run s i).pos.1=(run s j).pos.1 ∧
    (run s j).pos.2=(run s i).pos.2+16 ∧ linear a b (run s i).pos=L ∧
    linear a b (run s j).pos=L+16*b

variable {a b T N : Nat}

private theorem Cut.east_chord (ht : Cut false 1) (h : Tube s 0 a b L (16*b))
    (hb : 0<b) (hab : b<a) (hf : FiniteSupport s.board) (he : EscapesEast s) :
    Chord s a b L 0 := by
  let c := a-b
  have hc : 0 < c := by dsimp [c];omega
  have heq (p : Point) : linear a b p = (b:Int)*weight p + (c:Int)*p.1 := by
    have hc' : (c:Int)=(a:Int)-b := by dsimp [c];omega
    simp only [linear,weight,hc',Int.mul_add,Int.sub_mul]
    omega
  have hs (i : Nat) : L ≤ (b:Int)*weight (run s i).pos + (c:Int)*(run s i).pos.1 ∧
      (b:Int)*weight (run s i).pos + (c:Int)*(run s i).pos.1 ≤ L+16*b := by
    rw [←heq]
    simpa only [Int.natCast_mul,Int.cast_ofNat_Int] using h i (Nat.zero_le _)
  obtain ⟨A,h₀,hwhite⟩ := fresh_east_cut hf
  obtain ⟨U,Y,hx,ha,hl,hr⟩ := Brink.position s false L (A+1) 2
    (show 0 < (b:Int) by omega) (Int.natCast_nonneg c)
  have hg := Nat.gcd_le_right (2*b) hc
  simp only [Brink.aligned,Brink.shift,Brink.anchor,Bool.false_eq_true,ite_false,
    show U+(2:Nat)-2=U by omega] at hl hr
  rw [show 2*(b:Int)=((2*b:Nat):Int) by omega,Int.gcd_natCast_natCast] at hl
  have hn := Test.not_standard_of_unequal h (by omega) hb (by omega)
  obtain ⟨hbase,⟨i,hi,wi⟩,⟨j,hj,wj⟩⟩ := Cut.twins ht (d:=b) (c:=c) (X:=U+1)
    (by omega) (by omega) he hn (by omega) (fun p hp => hwhite p (by omega)) ha
    (by rw [Int.mul_add,Int.mul_one];omega) (by rw [Int.mul_add,Int.mul_one];omega) hs
  refine ⟨i,j,Nat.zero_le _,Nat.zero_le _,by omega,?_,?_,?_⟩
  · unfold weight at wi wj;omega
  · rw [heq,hi,wi];exact hbase
  · rw [heq,hj,wj,Int.mul_add,Int.mul_comm (b:Int) 15]
    rw [Int.mul_sub,Int.mul_one] at hbase
    omega

theorem Cut.chord (ht : Cut false 1) (h : Tube s T a b L (16*b))
    (hb : 0<b) (hab : b<a) (hf : FiniteSupport s.board) (N : Nat) :
    Chord s a b L N := by
  let t := T+N
  have h₀ : Tube (run s t) 0 a b L (16*b) := by
    intro i _
    rw [←run_add]
    exact h _ (by unfold t;omega)
  have hf' := finiteSupport_run _ hf t
  rcases (h₀.normalized (by omega) hb).escapes with he | hw
  · rw [run_zero] at he
    obtain ⟨i,j,_,_,hc⟩ := Cut.east_chord ht h₀ hb hab hf' he
    refine ⟨t+i,t+j,by unfold t;omega,by unfold t;omega,?_⟩
    rw [run_add s t i,run_add s t j]; exact hc
  · rw [run_zero] at hw
    have he : EscapesEast (rotateState .south (run s t)) := by
      intro x
      obtain ⟨n,hn⟩ := hw (-x)
      refine ⟨n,fun i hi => ?_⟩
      rw [rotate_run]
      change x < -(run (run s t) i).pos.1
      have := hn i hi
      omega
    obtain ⟨i,j,_,_,hc⟩ := Cut.east_chord ht (half_tube h₀) hb hab
      (finiteSupport_rotate hf' .south) he
    refine ⟨t+j,t+i,by unfold t;omega,by unfold t;omega,?_⟩
    rw [run_add s t i,run_add s t j]
    rw [rotate_run,rotate_run] at hc
    simp only [rotateState,rotatePoint,linear,Int.mul_neg,Int.natCast_mul,
      Int.cast_ofNat_Int] at hc ⊢
    omega

#print axioms Cut.twins
#print axioms Cut.chord
end LangtonsAnt.Oblique.Summit
