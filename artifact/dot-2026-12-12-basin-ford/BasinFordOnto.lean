import BasinFordStride
import BasinScreenReport

/-!
# Exact equality in the two-discoveries-per-axis lower bound

Turn the dominant signed axis to the east. The claimed stride holds
from the given onset T, with no additional delay or heading premise.
-/
namespace LangtonsAnt.Basin.Ford
open Ripple.Fibre

def course (s : State) (T : Nat) (v : Point) :=
  rotateState (Screen.facing v) (run s T)

variable {s : State} {P T K : Nat} {v : Point}

theorem positive (h : HighwayFrom s T P v) (hp : 0<P) :
    0<(rotatePoint (Screen.facing v) v).1 := by
  have hn := h.drift_ne_zero hp
  rw [Screen.face,peak]
  have ne : v.1≠0 ∨ v.2≠0 := by
    by_cases hx : v.1=0
    · exact Or.inr (fun hy => hn (Prod.ext hx hy))
    exact Or.inl hx
  omega

theorem bound (h : HighwayFrom s T P v) (hp : 0<P) (hk : Grows (volume s) P K) :
    2*peak v≤K ∧ K≤P := by
  refine ⟨(Screen.layers h hp hk).1,?_⟩
  rw [←(occupied h hp).mp hk,rankZeroReps]
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)

theorem course_moves (h : HighwayFrom s T P v) :
    HighwayFrom (course s T v) 0 P (rotatePoint (Screen.facing v) v) :=
  (onset h).rotate _

theorem course_word (s : State) (T : Nat) (v : Point) :
    readColor (course s T v)=readColor (run s T) := funext (rotate_readColor _ _)

theorem forward (h : HighwayFrom s T P v) (hp : 0<P) (hk : Grows (volume s) P K)
    (he : K≤2*peak v) : ∃ t, Forward (course s T v) t := by
  apply equality_march (course_moves h) hp (positive h hp)
  rw [course_word,(occupied h hp).mp hk,Screen.face,Int.natAbs_natCast]
  exact he

theorem straight (h : HighwayFrom s T P v) (hp : 0<P) (hk : Grows (volume s) P K)
    (he : K≤2*peak v) : Straight (course s T v) := by
  obtain ⟨_,hf⟩ := forward h hp hk he
  exact hf.straight (course_moves h) hp

theorem Straight.period (hs : Straight s) (h : HighwayFrom s 0 P v) :
    P=2*v.1.natAbs := by
  have hh (k : Nat) : (run s (2*k)).pos.1=s.pos.1+k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,hs,ih]
      omega
  have hx := hh P
  rw [show 2*P=0+P+P by omega,(h _ (Nat.zero_le _)).1] at hx
  dsimp only at hx
  rw [(h _ (Nat.zero_le _)).1,run_zero] at hx
  dsimp only at hx
  omega

theorem stride_iff (h : HighwayFrom s T P v) (hp : 0<P) :
    Straight (course s T v) ↔ P=2*peak v := by
  constructor
  · intro hs
    have hh := hs.period (course_moves h)
    rw [Screen.face,Int.natAbs_natCast] at hh
    exact hh
  · intro he
    have hk := (occupied h hp).mpr rfl
    exact straight h hp hk (Nat.le_trans (bound h hp hk).2 (Nat.le_of_eq he))

theorem iff_period (h : HighwayFrom s T P v) (hp : 0<P) (hk : Grows (volume s) P K) :
    K=2*peak v ↔ P=2*peak v := by
  refine ⟨fun he => (stride_iff h hp).mp (straight h hp hk (Nat.le_of_eq he)),?_⟩
  intro he
  obtain ⟨_,_⟩ := bound h hp hk
  omega

theorem injective (h : HighwayFrom s T P v) (hp : 0<P) (hk : Grows (volume s) P K)
    (he : K≤2*peak v) (i : Nat) : Fresh (run s T) i :=
  (exact_fresh (course_word s T v) i).mp ((straight h hp hk he).fresh i)

end LangtonsAnt.Basin.Ford
