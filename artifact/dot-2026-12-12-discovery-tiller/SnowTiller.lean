import SnowBreakerSharp

/-!
# Counting marks within a finite window

A regular window excludes only the unique first return to the
initial head. Later visits and every black discovery are allowed.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Wake.Tiller
open Ink Survey Late Shoal Squall

def Regular (s : State) (T n : Nat) : Prop :=
  ∀ i, T≤i → i<T+n → ¬First s i → Prior s i

variable {s : State} {n T l i : Nat}

theorem split_marks (s : State) (T : Nat) (h : l≤n) :
    marks s T n=marks s T l+marks s (T+l) (n-l) := by
  have := balance s T n
  have := balance s T l
  have he := balance s (T+l) (n-l)
  rw [show T+l+(n-l)=T+n by omega] at he
  omega

theorem Regular.tail (hr : Regular s T n) (h : l≤n) : Regular s (T+l) (n-l) :=
  fun i hi hj => hr i (by omega) (by omega)

theorem Regular.take (hr : Regular s T n) (h : l≤n) : Regular s T l :=
  fun i hi hj => hr i hi (by omega)

theorem white (hm : marks s T n=0) (hi : T≤i) (hj : i<T+n)
    (hf : First s i) : readColor s i=false := by
  unfold marks at hm
  rw [List.length_eq_zero_iff,List.filter_eq_nil_iff] at hm
  have hx := hm (i-T) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hi,fresh_iff.mpr hf,←hf.ink] at hx
  exact Bool.eq_false_iff.mpr (by simpa using hx)

theorem full (h : gain s T n=n) (hi : T≤i) (hj : i<T+n) : First s i := by
  apply Classical.byContradiction
  intro he
  have := old he
  have := monotone s hi
  have := monotone s (show i+1≤T+n by omega)
  unfold gain at h
  omega

theorem burst (h : gain s T 3=3) (hm : marks s T 3=0) : Triple s T := by
  have h₀ := full h (Nat.le_refl T) (by omega)
  have h₁ := full h (show T≤T+1 by omega) (by omega)
  have h₂ := full h (show T≤T+2 by omega) (by omega)
  exact ⟨h₀,h₁,h₂,white hm (by omega) (by omega) h₀,
    white hm (by omega) (by omega) h₁,white hm (by omega) (by omega) h₂⟩

theorem burst_end (ht : 2≤T) (h : Triple s T) :
    Prior s (T+3) ∧ ¬First s (T+3) ∧ ¬First s (T+4) := by
  obtain ⟨t,rfl⟩ : ∃ t, T=t+2 := ⟨T-2,by omega⟩
  exact ⟨⟨t,by omega,(Gust.returns h).1.symm⟩,Gust.old_pair h⟩

#print axioms split_marks
#print axioms Regular.tail
#print axioms Regular.take
#print axioms white
#print axioms full
#print axioms burst
#print axioms burst_end
end LangtonsAnt.Oblique.Clock.Snow.Wake.Tiller
