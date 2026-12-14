import NearSeparation

/-!
# Near-axis spread on one period

No primitivity of the period or drift is needed. A normal can be any
orthogonal integer vector, of either sign and with arbitrary scaling.
-/

namespace LangtonsAnt.NearAxis

variable {a b L U : Int} {s : State} {T P : Nat} {d : Point} {w : Nat → Bool}

private theorem phase_level (hp : 0<P) (hh : HighwayFrom s T P d)
    (ho : level a b d=0) (t : Nat) :
    ∃ i, i<P ∧ level a b (run s (T+t)).pos = level a b (run s (T+i)).pos := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t<P
    · exact ⟨t,ht,rfl⟩
    obtain ⟨i,hi,h⟩ := ih (t-P) (by omega)
    have he := (hh (T+(t-P)) (by omega)).1
    rw [show T+(t-P)+P=T+t by omega] at he
    refine ⟨i,hi,?_⟩
    rw [he,←h]
    simp only [level,Int.mul_add] at ho ⊢
    omega

theorem highway_span (hf : FiniteSupport s.board) (hp : 0<P) (hh : HighwayFrom s T P d)
    (ho : level a b d=0) :
    ∃ i j, i<P ∧ j<P ∧
      level a b (run s (T+i)).pos + spread a b ≤ level a b (run s (T+j)).pos := by
  obtain ⟨m,n,hm,hn,h⟩ := separation hf a b T
  obtain ⟨i,hi,hmi⟩ := phase_level hp hh ho (m-T)
  obtain ⟨j,hj,hnj⟩ := phase_level hp hh ho (n-T)
  rw [show T+(m-T)=m by omega] at hmi
  rw [show T+(n-T)=n by omega] at hnj
  exact ⟨i,j,hi,hj,by omega⟩

theorem highway_width (hf : FiniteSupport s.board) (hp : 0<P) (hh : HighwayFrom s T P d)
    (ho : level a b d=0)
    (hstrip : ∀ i, i<P → L≤level a b (run s (T+i)).pos ∧ level a b (run s (T+i)).pos≤U) :
    spread a b≤U-L := by
  obtain ⟨i,j,hi,hj,h⟩ := highway_span hf hp hh ho
  have := hstrip i hi
  have := hstrip j hj
  omega

private theorem realization_level (hc : ConsistentWord P w)
    (ho : level a b (wordDrift P w)=0) (t : Nat) :
    ∃ i, i<P ∧ level a b (run (wordRealization P w) t).pos = level a b (wordPos w i) := by
  have hp : 0<P := by
    cases P with
    | zero => have := hc.2.1; exact False.elim (this rfl)
    | succ p => omega
  rw [hc.realization_run hp]
  let j := P*(2*P)+t
  have hj := Nat.mod_lt j hp
  have hf : wordPos (repeatWord P w) (j%P) = wordPos w (j%P) :=
    congrArg Prod.fst (repeatWord_trace w (Nat.le_of_lt hj))
  refine ⟨j%P,hj,?_⟩
  change level a b (wordPos (repeatWord P w) j) = level a b (wordPos w (j%P))
  rw [repeatWord_position hc.1 j, hf]
  simp only [level,addPoint,scalePoint,Int.mul_add]
  rw [Int.mul_left_comm a _ (wordDrift P w).1,Int.mul_left_comm b _ (wordDrift P w).2]
  have hzero := congrArg (fun z : Int => ((j/P : Nat):Int)*z) ho
  simp only [level,Int.mul_add,Int.mul_zero] at hzero
  omega

theorem consistent_span (hc : ConsistentWord P w) (ho : level a b (wordDrift P w)=0) :
    ∃ i j, i<P ∧ j<P ∧ level a b (wordPos w i)+spread a b ≤ level a b (wordPos w j) := by
  obtain ⟨m,n,_,_,h⟩ := separation (wordRealization_finite P w) a b 0
  obtain ⟨i,hi,hmi⟩ := realization_level hc ho m
  obtain ⟨j,hj,hnj⟩ := realization_level hc ho n
  exact ⟨i,j,hi,hj,by omega⟩

theorem orthogonal_width (hc : ConsistentWord P w) (ho : level a b (wordDrift P w)=0)
    (hstrip : ∀ i, i<P → L≤level a b (wordPos w i) ∧ level a b (wordPos w i)≤U) :
    spread a b≤U-L := by
  obtain ⟨i,j,hi,hj,h⟩ := consistent_span hc ho
  have := hstrip i hi
  have := hstrip j hj
  omega

/-- Specialization with the same drift convention as FreshWedge.consistent_width. -/
theorem consistent_width (hc : ConsistentWord P w) (hd : wordDrift P w=(b,-a))
    (hstrip : ∀ i, i<P → L≤a*(wordPos w i).1+b*(wordPos w i).2 ∧
      a*(wordPos w i).1+b*(wordPos w i).2≤U) :
    spread a b≤U-L := by
  apply orthogonal_width hc _ hstrip
  rw [hd]
  simp only [level,Int.mul_neg,Int.mul_comm b a]
  omega

end LangtonsAnt.NearAxis
