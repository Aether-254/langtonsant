import MeanMinimal

/-!
# All signed diagonal tails and an effective mean-code drift bound

Period traffic applies to any exhibited translating period, including
multiples. The drift bound applies to a minimal positive translation
after choosing the escape orientation. Odd input spans are rounded down
to the actual even-span ceiling.
-/

namespace LangtonsAnt.DiagonalStrip.Mean
open S120 DiagonalMultipleLanes

variable {P T S W m q : Nat} {s : State} {B z : Int}

def periodRate (W : Nat) := 4 * tot (W/2) Motif.envelope - 2
def bits (W : Nat) := alphabetCost (W/2)
def driftLimit (W : Nat) := 2 ^ bits W
def periodLimit (W : Nat) := driftLimit W * periodRate W

theorem tot_mono {q r : Nat} (h : q ≤ r) (f : Nat → Nat) : tot q f ≤ tot r f := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => rw [tot_succ]; omega

theorem cost_mono {q r : Nat} (h : q ≤ r) : alphabetCost q ≤ alphabetCost r := by
  refine Nat.le_trans ?_ (tot_mono h (fun j => Motif.envelope j * (r-j)))
  exact tot_le (fun j _ => Nat.mul_le_mul_left _ (by omega))

theorem Frame.period_cap (f : Frame s m P q) (hq : q ≤ W/2) :
    P ≤ m * periodRate W := by
  have h := Motif.period_half f.consistent f.positive f.drift f.span
  have he := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left m (tot_mono hq Motif.envelope))
  rw [periodRate, Nat.mul_sub, Nat.mul_left_comm m 4]
  omega

theorem flip_strip
    (hs : ∀ n, S ≤ n → B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+W) :
    ∀ n, S ≤ n → -B-W ≤ weight (run (rotateState .south s) n).pos ∧
      weight (run (rotateState .south s) n).pos ≤ -B-W+W := by
  intro n hn
  rw [rotate_run]
  obtain ⟨ha,hb⟩ := hs n hn
  change -B-(W:Int) ≤ -(run s n).pos.1 + -(run s n).pos.2 ∧
    -(run s n).pos.1 + -(run s n).pos.2 ≤ -B-(W:Int)+(W:Int)
  unfold weight at ha hb
  omega

theorem positive_shift (hz : 0 < z) (hh : HighwayFrom s T P (z,-z)) :
    HighwayFrom s T P (diagDrift z.natAbs) := by
  rw [diagDrift, Int.natAbs_of_nonneg (Int.le_of_lt hz)]
  exact hh

theorem period_of_eventual_strip (hf : FiniteSupport s.board)
    (hs : ∀ n, S ≤ n → B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+W)
    (hp : 0 < P) (hz : z ≠ 0) (hh : HighwayFrom s T P (z,-z)) :
    P ≤ z.natAbs * periodRate W := by
  by_cases hpos : 0 < z
  · obtain ⟨_,_,hq,f⟩ := prepare hf hs hp (by omega) (positive_shift hpos hh)
    exact f.period_cap hq
  · have hrot : HighwayFrom (rotateState .south s) T P (-z,-(-z)) := hh.rotate .south
    obtain ⟨_,_,hq,f⟩ := prepare (finiteSupport_rotate hf .south) (flip_strip hs)
      hp (by omega) (positive_shift (by omega) hrot)
    simpa only [Int.natAbs_neg] using f.period_cap hq

theorem positive_limit (hf : FiniteSupport s.board)
    (hs : ∀ n, S ≤ n → B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+W)
    (ha : admissible s m) :
    ∃ t p d, 0 < p ∧ 0 < d ∧ d ≤ driftLimit W ∧ HighwayFrom s t p (diagDrift d) := by
  obtain ⟨d, ⟨hd,t,p,hp,hh⟩, hmin⟩ := choose_min ha
  obtain ⟨a,q,hq,f⟩ := prepare hf hs hp hd hh
  have he := f.drift_bound (hmin.frame a)
  have hu : 2 ^ alphabetCost q ≤ driftLimit W := Nat.pow_le_pow_right (by decide) (cost_mono hq)
  exact ⟨t,p,d,hp,hd,Nat.le_trans he hu,hh⟩

theorem signed_limit (s : State) (B : Int) (W S : Nat) (hf : FiniteSupport s.board)
    (hs : ∀ n, S ≤ n → B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+W) :
    ∃ t p : Nat, ∃ z : Int, 0 < p ∧ z ≠ 0 ∧ z.natAbs ≤ driftLimit W ∧
      HighwayFrom s t p (z,-z) := by
  obtain ⟨T,P,z,hp,hz,hh,_⟩ := eventual_strip_translating_tail s B W S hf hs
  by_cases hpos : 0 < z
  · have ha : admissible s z.natAbs := ⟨by omega,T,P,hp,positive_shift hpos hh⟩
    obtain ⟨t,p,d,hp',hd,hb,h⟩ := positive_limit hf hs ha
    exact ⟨t,p,d,hp',by omega,by simpa using hb,h⟩
  · have hrot : HighwayFrom (rotateState .south s) T P (-z,-(-z)) := hh.rotate .south
    have ha : admissible (rotateState .south s) (-z).natAbs :=
      ⟨by omega,T,P,hp,positive_shift (by omega) hrot⟩
    obtain ⟨t,p,d,hp',hd,hb,h⟩ :=
      positive_limit (finiteSupport_rotate hf .south) (flip_strip hs) ha
    have hu := h.rotate .south
    rw [rotate_south_twice] at hu
    exact ⟨t,p,-(d:Int),hp',by omega,by simpa using hb,hu⟩

theorem effective_bounds (s : State) (B : Int) (W S : Nat) (hf : FiniteSupport s.board)
    (hs : ∀ n, S ≤ n → B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+W) :
    ∃ t p : Nat, ∃ z : Int, 0 < p ∧ z ≠ 0 ∧ z.natAbs ≤ driftLimit W ∧
      p ≤ z.natAbs * periodRate W ∧ p ≤ periodLimit W ∧
      HighwayFrom s t p (z,-z) ∧ ∀ j, readColor s (t+j+p) = readColor s (t+j) := by
  obtain ⟨t,p,z,hp,hz,hb,hh⟩ := signed_limit s B W S hf hs
  have hu := period_of_eventual_strip hf hs hp hz hh
  exact ⟨t,p,z,hp,hz,hb,hu,Nat.le_trans hu (Nat.mul_le_mul_right _ hb),hh,
    fun j => hh.reads_periodic (by omega)⟩

end LangtonsAnt.DiagonalStrip.Mean
