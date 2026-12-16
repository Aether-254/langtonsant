import SignWallAxis

/-!
# Maximum principle between bounded endpoints

A first maximum too far from all exceptional sites is bracketed
by a clean 2P-window. Its P-spaced levels are an arithmetic
progression, so it cannot be a first maximum.
-/

namespace LangtonsAnt.SignTrace.Wall

variable {s : State} {X : List Point} {T P a b i : Nat}
variable {x plus : Bool} {L : Int}

theorem earliest (f : Nat → Int) (hab : a≤b) :
    ∃ i, a≤i ∧ i≤b ∧ (∀ j, a≤j → j≤b → f j≤f i) ∧
      (∀ j, a≤j → j<i → f j<f i) := by
  induction hab with
  | refl => exact ⟨a,by omega,by omega,fun j _ _ => by simp [show j=a by omega],
      fun _ _ _ => by omega⟩
  | @step b hab ih =>
    obtain ⟨i,hi,hb,hm,hf⟩ := ih
    by_cases ht : f (b+1)≤f i
    · refine ⟨i,hi,by omega,?_,hf⟩
      intro j hj hk
      by_cases hh : j≤b
      · exact hm j hj hh
      rw [show j=b+1 by omega]
      exact ht
    refine ⟨b+1,by omega,by omega,?_,?_⟩
    · intro j hj hk
      by_cases hh : j≤b
      · exact Int.le_trans (hm j hj hh) (by omega)
      simp [show j=b+1 by omega]
    intro j hj hk
    exact Int.lt_of_le_of_lt (hm j hj (by omega)) (by omega)

theorem balanced (h : Driven s X T P) (ha : T≤a) (hx : Clear s X a (2*P))
    (x plus : Bool) :
    level x plus s a+level x plus s (a+P+P)=2*level x plus s (a+P) := by
  obtain ⟨d,h0,h1⟩ := midpoint h ha hx
  unfold level
  rw [h1,h0,adds,adds]
  omega

theorem maximum (h : Driven s X T P) (ha : T≤a)
    (hx : ∀ p∈X, axis x plus p≤L)
    (hl : level x plus s a≤L) (hr : level x plus s b≤L)
    (hi : a≤i) (hb : i≤b) : level x plus s i≤L+↑(P/2) := by
  obtain ⟨m,hm,hm',ht,hf⟩ :=
    earliest (level x plus s) (Nat.le_trans hi hb)
  apply Int.le_trans (ht i hi hb)
  have hp := h.1
  have he := parity h
  by_cases hu : level x plus s m≤L+↑(P/2)
  · exact hu
  have left : a+P≤m := by
    by_cases hh : a+P≤m
    · exact hh
    have := near x plus s (by omega : m≤a+2*(P/2)) (by omega)
    omega
  have right : m+P≤b := by
    by_cases hh : m+P≤b
    · exact hh
    have := near x plus s (by omega : m≤b+2*(P/2)) (by omega)
    omega
  have hc : Clear s X (m-P) (2*P) := by
    intro j hj hxj
    have hz : level x plus s (m-P+j)≤L := hx _ hxj
    have := near x plus s (by omega : m≤m-P+j+2*(P/2)) (by omega)
    omega
  have hh := balanced h (by omega) hc x plus
  rw [Nat.sub_add_cancel (by omega : P≤m)] at hh
  have := hf (m-P) (by omega) (by omega)
  have := ht (m+P) (by omega) right
  omega

end LangtonsAnt.SignTrace.Wall
