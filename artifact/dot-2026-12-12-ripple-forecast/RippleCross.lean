import RippleTariff
import DiagonalMultipleLanes

/-!
# Packing first visits across a diagonal band

Any translating orbit with the prescribed first-visit pattern occupies
twelve full translation classes of one parity and ten of the other
per 104 ticks. This constrains all diagonal speeds, not just the
standard two-cell displacement.
-/
namespace LangtonsAnt.Ripple.Fibre
open DiagonalMultipleLanes

variable {a : State} {U T P W d : Nat} {v : Point} {L : Int} {q : Direction}

def transverse (q : Direction) (p : Point) := weight (rotatePoint q p)

def band (a : State) (T P : Nat) (q : Direction) (L : Int) (W : Nat) :=
  ∀ i, i<P → L≤transverse q (run a (T+i)).pos ∧ transverse q (run a (T+i)).pos≤L+W

def shade (a : State) (U : Nat) (L : Int) : Nat := ((weight a.pos+U-L)%2).toNat

theorem transverse_parity (a : State) (q : Direction) (n : Nat) :
    (transverse q (run a n).pos-weight a.pos-n)%2=0 := by
  have hh : (weight (run a n).pos-weight a.pos-n)%2=0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [run_succ]
      simp only [step,weight] at ih ⊢
      cases turn ((run a n).board (run a n).pos) (run a n).dir <;>
        simp only [move] <;> omega
  cases q <;> simp only [transverse,rotatePoint,weight] at * <;> omega

theorem diagonal_slots (hd : 0<d) (hv : rotatePoint q v=diagDrift d)
    (p s : Point) (h₁ : transverse q p=transverse q s)
    (h₂ : (rotatePoint q p).1%(d:Int)=(rotatePoint q s).1%(d:Int)) :
    Drift.SameClass v p s := by
  have ht := (sameClass_diagDrift_iff hd _ _).mpr ⟨show layer (rotatePoint q p)=
    layer (rotatePoint q s) from h₁,h₂⟩
  rw [←hv] at ht
  simpa only [rotatePoint_inverse] using rotate_class (inverseRotation q) ht

theorem Profile.diagonal (h : Profile a U) (hr : HighwayFrom a T P v)
    (hp : 0<P) (hd : 0<d) (hv : rotatePoint q v=diagDrift d) (hh : band a T P q L W) :
    12*(P/104)≤d*rows W (shade a U L) ∧ 10*(P/104)≤d*rows W (1-shade a U L) := by
  have hl (p : Point) : 0≤(rotatePoint q p).1%(d:Int) ∧ (rotatePoint q p).1%(d:Int)<d :=
    ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
  have price (b : Nat) {r : Nat} := h.tariff hr hp (m:=2) (r:=r) (by decide) b (transverse q)
    (fun p => (rotatePoint q p).1%(d:Int)) (diagonal_slots hd hv) hl hh
  rw [←parity_shares.1,←parity_shares.2]
  constructor
  · apply price 0
    intro i _ hi
    have := transverse_parity a q (T+i)
    unfold shade offset104 at *
    omega
  · apply price 1
    intro i _ hi
    have := transverse_parity a q (T+i)
    unfold shade offset104 at *
    omega

theorem Profile.pressure (h : Profile a U) (hr : HighwayFrom a T P v)
    (hp : 0<P) (hd : 0<d) (hv : rotatePoint q v=diagDrift d) (hh : band a T P q L W) :
    24*(P/104)≤d*(W+2) ∧ 10*(P/104)≤d*((W+1)/2) ∧ 22*(P/104)≤d*(W+1) := by
  obtain ⟨h₁,h₂⟩ := h.diagonal hr hp hd hv hh
  have h₃ : shade a U L≤1 := by unfold shade;omega
  have hj := Nat.mul_le_mul_left d (show 2*rows W (shade a U L)≤W+2 by unfold rows;omega)
  have hsum : rows W (shade a U L)+rows W (1-shade a U L)=W+1 := by unfold rows;omega
  have hg := congrArg (fun n => d*n) hsum
  rw [Nat.mul_add] at hg
  rw [Nat.mul_left_comm] at hj
  have hrow : rows W (shade a U L)=(W+1)/2 ∨ rows W (1-shade a U L)=(W+1)/2 := by
    unfold rows;omega
  rcases hrow with hrow|hrow
  · rw [hrow] at h₁
    have hz : 24*(P/104)≤d*(W+2) := by
      rw [hrow] at hj
      omega
    rw [hrow] at hg
    omega
  · rw [hrow] at h₂ hg
    omega

theorem Profile.narrow (h : Profile a U) (hf : FiniteSupport a.board)
    (hr : HighwayFrom a T P v) (hp : 0<P) (hd : 0<d)
    (hv : rotatePoint q v=diagDrift d) (hh : band a T P q L W)
    (hw : d*(W+2)<48) : EventuallyStandard a := by
  have := (h.pressure hr hp hd hv hh).1
  apply h.short hf hp (by omega) (U:=T)
  exact fun _ hn => hr.reads_periodic hn

theorem Profile.two (h : Profile a U) (hf : FiniteSupport a.board)
    (hr : HighwayFrom a T P v) (hp : 0<P) (hv : rotatePoint q v=(2,-2))
    (hh : band a T P q L W) (hw : W≤21) : EventuallyStandard a :=
  h.narrow hf hr hp (d:=2) (by decide) hv hh (by omega)

end LangtonsAnt.Ripple.Fibre
