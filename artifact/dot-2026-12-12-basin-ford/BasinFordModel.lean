import BasinFordTarget

/-!
# Rotate the prescribed staircase to the requested signed vector

The heading and the board are both rotated. A translating period
observed only later on an already translating orbit propagates back
to the initial point of that orbit.
-/
namespace LangtonsAnt.Basin.Ford.Weave

def transverse (v : Point) := (rotatePoint (Screen.facing v) v).2

def script (v : Point) := block (peak v) (north (peak v) (transverse v))

def model (v : Point) := rotateState (inverseRotation (Screen.facing v)) (seed (script v))

variable {s : State} {v w : Point} {P Q T : Nat}

theorem retime (h : HighwayFrom s 0 Q w) (hp : 0<Q) (hh : HighwayFrom s T P v) :
    HighwayFrom s 0 P v := by
  induction T with
  | zero => exact hh
  | succ T ih =>
    apply ih
    intro i hi
    have hx := hh (i+Q) (by omega)
    rw [show i+Q+P=i+P+Q by omega,(h _ (Nat.zero_le _)).1,(h _ (Nat.zero_le _)).1,
      (h _ (Nat.zero_le _)).2,(h _ (Nat.zero_le _)).2] at hx
    refine ⟨?_,hx.2⟩
    have he := hx.1
    simp only [Prod.mk.injEq] at he
    exact Prod.ext (by dsimp;omega) (by dsimp;omega)

theorem cross_le (v : Point) : (transverse v).natAbs≤peak v := by
  unfold transverse peak
  cases Screen.facing v <;> simp only [rotatePoint] <;> omega

theorem cross_lt (hne : v.1.natAbs≠v.2.natAbs) : (transverse v).natAbs<peak v := by
  unfold transverse peak Screen.facing
  split <;> split <;> simp only [rotatePoint] <;> omega

theorem cross_parity (hp : v.1%2=v.2%2) : (peak v:Int)%2=transverse v%2 := by
  rw [←Screen.face]
  unfold transverse
  cases Screen.facing v <;> simp only [rotatePoint] <;> omega

theorem moves (hp : v.1%2=v.2%2) :
    HighwayFrom (model v) 0 (2*peak v) v := by
  have h := target (cross_le v) (cross_parity hp)
  have h₀ : HighwayFrom (seed (script v)) 0 (2*peak v) (rotatePoint (Screen.facing v) v) := by
    rw [show rotatePoint (Screen.facing v) v=((peak v:Int),transverse v) from
      Prod.ext (Screen.face _) rfl]
    exact h
  have hh := h₀.rotate (inverseRotation (Screen.facing v))
  rw [rotatePoint_inverse] at hh
  exact hh

theorem positive_peak (hv : v≠(0,0)) : 0<peak v := by
  by_cases hx : v.1=0
  · have hy : v.2≠0 := fun he => hv (Prod.ext hx he)
    unfold peak;omega
  unfold peak;omega

theorem minimal (hp : v.1%2=v.2%2) (hne : v.1.natAbs≠v.2.natAbs)
    (h : HighwayFrom (model v) T P w) : 2*peak v∣P := by
  have h₀ := retime (moves hp) (by have := cross_lt hne;omega) h
  have hr := h₀.rotate (Screen.facing v)
  have inv (q : Direction) (a : State) : rotateState q (rotateState (inverseRotation q) a)=a := by
    have hi := rotateState_inverse (inverseRotation q) a
    rwa [show inverseRotation (inverseRotation q)=q by cases q <;> rfl] at hi
  rw [model,inv] at hr
  obtain ⟨ha,hb⟩ := proper (cross_lt hne) (cross_parity hp)
  exact least ha hb hr

end LangtonsAnt.Basin.Ford.Weave
