import BasinReach

/-!
# Discovery rate on a finite-support translating trajectory

Choose an orientation carrying a component of largest absolute value
to the positive x-axis. At the onset of the translating tail the
board still has finite support. Counting all drift-column buckets
therefore gives a lower bound for the number of occupied full drift
classes. This is the gain in distinct first visits in the whole
original trajectory, including any prefix before translation.
-/
namespace LangtonsAnt.Basin
open Ripple.Fibre

variable {s : State} {P T K : Nat} {v : Point}

def peak (v : Point) := max v.1.natAbs v.2.natAbs

theorem align (v : Point) : ∃ r, (rotatePoint r v).1=(peak v:Int) := by
  by_cases h : v.2.natAbs≤v.1.natAbs
  · rw [peak,Nat.max_eq_left h]
    by_cases ha : 0≤v.1
    · exact ⟨.north,by simp only [rotatePoint];omega⟩
    · exact ⟨.south,by simp only [rotatePoint];omega⟩
  · rw [peak,Nat.max_eq_right (by omega)]
    by_cases ha : 0≤v.2
    · exact ⟨.east,by simp only [rotatePoint];omega⟩
    · exact ⟨.west,by simp only [rotatePoint];omega⟩

theorem occupied_floor (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hp : 0<P) :
    6*peak v≤(rankZeroReps P (readColor (run s T))).length := by
  obtain ⟨r,hr⟩ := align v
  by_cases hzero : peak v=0
  · simp [hzero]
  have hh := six_east (finiteSupport_rotate (finiteSupport_run s hf T) r)
    ((onset h).rotate r) hp (by omega)
  rw [hr,show readColor (rotateState r (run s T))=readColor (run s T) from
    funext (rotate_readColor r (run s T))] at hh
  simpa using hh

theorem discovery (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hp : 0<P) (hg : Grows (volume s) P K) : 6*peak v≤K := by
  rw [←(occupied h hp).mp hg]
  exact occupied_floor hf h hp

theorem pays (hf : FiniteSupport s.board) (h : HighwayFrom s T P v) (hp : 0<P) :
    ∃ K, 6*peak v≤K ∧ Grows (volume s) P K := by
  obtain ⟨K,hg⟩ := translated (a:=s) (P:=P) (U:=T) (fun _ hn => h.reads_periodic hn)
  exact ⟨K,discovery hf h hp hg,hg⟩

theorem window (hf : FiniteSupport s.board) (h : HighwayFrom s T P v) (hp : 0<P) :
    ∃ N, ∀ n, N≤n → volume s n+6*peak v≤volume s (n+P) := by
  obtain ⟨K,hk,M,hm⟩ := pays hf h hp
  exact ⟨M,fun n hn => by rw [hm n hn]; omega⟩

end LangtonsAnt.Basin
