import PassageSlope
import PassageObliqueTube

/-!
# Steep finite bands characterize oblique translation

A bounded-spread hypothesis is needed only down each individual column,
only inside the chosen band and only for its observed prefix. Positions
of the column intervals are unrestricted; there is no slope constraint
except for one pair of points in each selected band.
-/
namespace LangtonsAnt.FinitePassage
open DiagonalStrip

variable {s : State}

def SteepBands (s : State) : Prop :=
  ∃ H k : Nat, ∀ U : Nat, ∃ (A B : Int) (N i j d : Nat),
    FreshBand s A B N ∧ BandFibers s A B H N ∧ i < N ∧ j < N ∧
    A ≤ (run s i).pos.1 ∧ (run s j).pos.1 < B ∧
    (run s j).pos.1 = (run s i).pos.1 + d ∧
    U ≤ d ∧ d ≤ k*((run s j).pos.2 - (run s i).pos.2).natAbs

def EastObliqueTail (s : State) : Prop :=
  ∃ (T P : Nat) (v : Point), 0 < P ∧ 0 < v.1 ∧ v.2 ≠ 0 ∧ HighwayFrom s T P v

theorem SteepBands.east_oblique (h : SteepBands s) : EastObliqueTail s := by
  obtain ⟨H,k,hs⟩ := h
  obtain ⟨A,B,N,i,j,d,hfr,hf,hi,hj,ha,hb,hd,hu,hsl⟩ := hs (slopeCost (2*k) H + 1)
  obtain ⟨T,P,v,hP,_,hx,hh,_⟩ := hf.slope_trigger hfr (2*k) hi hj ha hb hd
    (by rw [Nat.mul_assoc];omega)
  refine ⟨T,P,v,hP,hx,?_,hh⟩
  intro hy
  obtain ⟨M,hM⟩ := bounded_periodic (fun t => (run s t).pos.2.natAbs)
    (T:=T) (P:=P) hP (fun t ht => by rw [(hh t ht).1];simp [hy])
  obtain ⟨_,_,_,a,b,_,_,_,_,_,_,_,_,h₁,h₂⟩ := hs (k*(2*M)+1)
  have := hM a
  have := hM b
  have := Nat.mul_le_mul_left k (show ((run s b).pos.2 - (run s a).pos.2).natAbs ≤
    2*M by omega)
  omega

theorem ConeBound.band_fibers (h : ConeBound s) :
    ∃ H : Nat, ∀ (A B : Int) (N : Nat), BandFibers s A B H N := by
  obtain ⟨b,H,hb⟩ := h
  refine ⟨H,?_⟩
  intro A B N i j hi hj ha hu he
  have ht : Thin s A B b H N := fun i _ j _ _ _ => hb i j
  exact (ht.axis_pair hj hi (by omega) (by omega) ha hu).1 he.symm

theorem drift_steps {T P : Nat} {v : Point} (h : HighwayFrom s T P v)
    {i : Nat} (hi : T ≤ i) (n : Nat) :
    (run s (i+P*n)).pos.1 = (run s i).pos.1 + n*v.1 ∧
    (run s (i+P*n)).pos.2 = (run s i).pos.2 + n*v.2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,(h (i+P*n) (by omega)).1]
    simp only [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
    omega

theorem EastObliqueTail.steep (h : EastObliqueTail s) (hf : FiniteSupport s.board) :
    SteepBands s := by
  obtain ⟨T,P,v,hP,hx,hy,hh⟩ := h
  have hn : NonaxialTail s := ⟨T,P,v,hP,by omega,hy,hh⟩
  obtain ⟨H,hH⟩ := (cone_of_tube (tube_of_nonaxial hn)).band_fibers
  obtain ⟨A,h₀,hw⟩ := fresh_east_cut hf
  refine ⟨H,v.1.natAbs,?_⟩
  intro U
  let m := (A-(run s T).pos.1).toNat
  let i := T+P*m
  let j := i+P*U
  let d := v.1.natAbs*U
  let B := (run s j).pos.1+1
  have hi : T ≤ i := by dsimp [i];omega
  have hj : T ≤ j := by dsimp [j];omega
  have ha : A ≤ (run s i).pos.1 := by
    have hm := (drift_steps hh (i:=T) (Nat.le_refl T) m).1
    have hmul := Int.mul_le_mul_of_nonneg_left (show 1 ≤ v.1 by omega)
      (show 0 ≤ (m:Int) by omega)
    rw [Int.mul_one] at hmul
    have ht : A-(run s T).pos.1 ≤ (m:Int) := by dsimp only [m];omega
    change A ≤ (run s (T+P*m)).pos.1
    omega
  have hd : (run s j).pos.1 = (run s i).pos.1 + d := by
    have hm := (drift_steps hh hi U).1
    dsimp only [j,d]
    rw [hm,Int.natCast_mul,Int.mul_comm (U:Int),show (v.1.natAbs:Int) = v.1 by omega]
  have hy' : U ≤ ((run s j).pos.2 - (run s i).pos.2).natAbs := by
    have hm : (run s j).pos.2 - (run s i).pos.2 = U*v.2 := by
      have := (drift_steps hh hi U).2
      dsimp only [j];omega
    rw [hm,Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_right U (Int.natAbs_pos.mpr hy)
  have he : B ≤ (run s (j+P)).pos.1 := by
    rw [(hh j hj).1]
    dsimp only [B];omega
  exact ⟨A,B,j+P,i,j,d,⟨h₀,hw,he⟩,hH _ _ _,by dsimp only [j];omega,by omega,
    ha,by dsimp only [B];omega,hd,Nat.le_mul_of_pos_left U (by omega),
      Nat.mul_le_mul_left _ hy'⟩

theorem steep_iff_east_oblique (hf : FiniteSupport s.board) :
    SteepBands s ↔ EastObliqueTail s :=
  ⟨SteepBands.east_oblique,fun h => h.steep hf⟩

theorem steep_iff_nonaxial (hf : FiniteSupport s.board) :
    (∃ r : Direction, SteepBands (rotateState r s)) ↔ NonaxialTail s := by
  constructor
  · rintro ⟨r,h⟩
    obtain ⟨T,P,v,hP,hx,hy,hh⟩ := h.east_oblique
    have hr := hh.rotate (inverseRotation r)
    rw [rotateState_inverse] at hr
    refine ⟨T,P,_,hP,?_,?_,hr⟩ <;>
      cases r <;> simp only [inverseRotation,rotatePoint] <;> omega
  · rintro ⟨T,P,v,hP,hx,hy,hh⟩
    by_cases he : 0 < v.1
    · refine ⟨.north,(steep_iff_east_oblique (finiteSupport_rotate hf _)).2 ?_⟩
      exact ⟨T,P,_,hP,he,hy,hh.rotate .north⟩
    · refine ⟨.south,(steep_iff_east_oblique (finiteSupport_rotate hf _)).2 ?_⟩
      exact ⟨T,P,rotatePoint .south v,hP,by simp [rotatePoint];omega,
        by simp [rotatePoint,hy],hh.rotate .south⟩

end LangtonsAnt.FinitePassage

