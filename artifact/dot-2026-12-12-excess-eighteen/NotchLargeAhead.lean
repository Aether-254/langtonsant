import NotchLargePrefix

/-!
## Opposite distant contacts follow from separation of the two core paths

Coordinates are normalized only by a rotation and a translation.
The reversed standard prefix eventually runs southwest. If the forward
path remains disjoint from both of its coordinate ranges, it must
eventually run northeast in this frame. No standardity of the forward
path is needed.
-/
namespace LangtonsAnt.LowBlack.WideNotch
open VirginCorner BoardTrace Notch Cluster

private theorem normalized {u v : State} (d : Direction) (p : Point) (h : Separate u v) :
    Separate (localState d p u) (localState d p v) := by
  intro R
  obtain ⟨T,hT⟩ := h (R+p.1.natAbs+p.2.natAbs)
  refine ⟨T,fun i hi j hj => ?_⟩
  have hb := hT i hi j hj
  rw [localState_run,localState_run]
  cases d <;> simp only [Outside,localState,localPoint,inverseRotation,rotatePoint,subPoint] at hb ⊢ <;>
    omega

private theorem crossing (v : State) (b : Bool) {i j : Nat} {a : Int} (hij : i ≤ j)
    (hi : a ≤ coord b (run v i).pos) (hj : coord b (run v j).pos ≤ a) :
    ∃ t ≥ i, coord b (run v t).pos = a := by
  induction j with
  | zero =>
    have h : i = 0 := by omega
    exact ⟨i,by omega,by rw [← h] at hj;omega⟩
  | succ j ih =>
    by_cases ht : i = j+1
    · exact ⟨i,by omega,by rw [← ht] at hj;omega⟩
    by_cases hx : coord b (run v j).pos ≤ a
    · exact ih (by omega) hx
    have ha : coord b (run v j).pos - 1 ≤ coord b (run v (j+1)).pos := by
      rw [run_succ]
      simp only [step]
      cases b <;> cases turn ((run v j).board (run v j).pos) (run v j).dir <;>
        simp [coord,move] <;> omega
    exact ⟨j+1,hij,by omega⟩

private theorem northeast {u v : State}
    (hs : Separate u v) (hv : Advances v (-2,-2)) : Advances u (2,2) := by
  intro R
  obtain ⟨T,hT⟩ := hs 0
  let B := R+(run v T).pos.1.natAbs+(run v T).pos.2.natAbs
  obtain ⟨U,hU⟩ := hs B
  refine ⟨U+T,fun j hj => ?_⟩
  have hout := (hU j (by omega) U (Nat.le_refl _)).1
  obtain ⟨A,hA⟩ := hv ((run u j).pos.1.natAbs+(run u j).pos.2.natAbs)
  have hh := hA (A+T) (by omega)
  simp only [along,show ¬ (0 : Int) < -2 by decide,ite_false] at hh
  simp only [B,Outside] at hout
  have h₀ : (run v T).pos.1 < (run u j).pos.1 := by
    apply Int.lt_of_not_ge
    intro he
    obtain ⟨t,ht,hx⟩ := crossing v false (i := T) (j := A+T) (by omega) he (by
      change (run v (A+T)).pos.1 ≤ _;omega)
    exact (hT j (by omega) _ ht).2.2.1 hx.symm
  have h₁ : (run v T).pos.2 < (run u j).pos.2 := by
    apply Int.lt_of_not_ge
    intro he
    obtain ⟨t,ht,hx⟩ := crossing v true (i := T) (j := A+T) (by omega) he (by
      change (run v (A+T)).pos.2 ≤ _;omega)
    exact (hT j (by omega) _ ht).2.2.2 hx.symm
  simp only [along,show (0 : Int) < 2 by decide,ite_true];omega

theorem ahead {u v : State} {d : Direction} {p : Point} {T : Nat}
    (ha : Caps.Aligned v d p T) (hs : Separate u v) :
    Advances (localState d p u) (2,2) := by
  apply northeast (normalized d p hs)
  intro R
  obtain ⟨J,_,hJ⟩ := blank_distant R
  refine ⟨T+J,fun i hi => ?_⟩
  obtain ⟨l,rfl⟩ : ∃ l, i = T+l := ⟨i-T,by omega⟩
  have hp := (hJ (12080+l) (by omega) J (Nat.le_refl _)).1
  rw [localState_run]
  simp only [localState,(ha l).1,localPoint_place,along,show ¬ (0 : Int) < -2 by decide,ite_false]
  omega

end LangtonsAnt.LowBlack.WideNotch
