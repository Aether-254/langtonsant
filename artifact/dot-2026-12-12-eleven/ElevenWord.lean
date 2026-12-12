import ElevenClock

/-!
# Rank, speed and cyclic words

Use the sign convention x+3y or x−3y. The latter is the negative of
the internal rank, so its lower endpoint reflects to −B−32.
-/
namespace LangtonsAnt.Oblique.Eleven
variable {s : State} {m y : Int} {P T : Nat} {w : Nat → Bool}

def tilt (q : Bool) (p : Point) : Int :=
  if q then p.1+3*p.2 else p.1-3*p.2

theorem Checked.clock (tab : Checked)
    (h : HighwayFrom s T P (m,y)) (hf : FiniteSupport s.board) (hp : 0 < P)
    (hm : 0 < m) (q : Bool) (B : Int)
    (hs : ∀ t, T ≤ t → B ≤ tilt q (run s t).pos ∧ tilt q (run s t).pos ≤ B+32) :
    46*m ≤ P := by
  have hh : HighwayFrom (run s T) 0 P (m,y) := by
    intro i _
    simp only [←run_add,←Nat.add_assoc]
    exact h (T+i) (by omega)
  apply tab.speed (q := q) (L := if q then B else -B-32) _
    (finiteSupport_run s hf T) hh hp hm
  intro t
  rw [←run_add]
  have := hs (T+t) (by omega)
  cases q <;> simp [tilt,rank] at * <;> omega

theorem offset (p v : Point) (k : Nat) (q : Bool) :
    tilt q (addPoint p (scalePoint v (k:Nat))) = tilt q p + k*tilt q v := by
  cases q <;> simp [tilt,addPoint,scalePoint,Int.mul_add,Int.mul_sub] <;>
    rw [Int.mul_left_comm (k:Int) 3 v.2] <;> omega

theorem Checked.word_clock (tab : Checked) (hc : ConsistentWord P w)
    (q : Bool) (hm : 0 < (wordDrift P w).1) (hv : tilt q (wordDrift P w) = 0)
    (B : Int) (hs : ∀ i, i < P →
      B ≤ tilt q (wordPos w i) ∧ tilt q (wordPos w i) ≤ B+32) :
    46*(wordDrift P w).1 ≤ P := by
  have hp : 0 < P := by
    cases P with
    | zero => exact (hc.2.1 rfl).elim
    | succ n => omega
  apply tab.clock (y := (wordDrift P w).2) (hc.realization_highway hp)
    (wordRealization_finite P w) hp hm q B
  intro t _
  rw [hc.realization_run hp]
  let j := P*(2*P)+t
  change B ≤ tilt q (wordPos (repeatWord P w) j) ∧
    tilt q (wordPos (repeatWord P w) j) ≤ B+32
  have hi := Nat.mod_lt j hp
  have he : wordPos (repeatWord P w) (j%P) = wordPos w (j%P) :=
    congrArg Prod.fst (repeatWord_trace w (Nat.le_of_lt hi))
  rw [repeatWord_position hc.1 j,he,offset,hv,Int.mul_zero,Int.add_zero]
  exact hs _ hi

theorem Checked.word_no_short (tab : Checked) (hc : ConsistentWord P w)
    (q : Bool) (hd : wordDrift P w = if q then (3,-1) else (3,1))
    (hu : P ≤ 137) (B : Int) (hs : ∀ i, i < P →
      B ≤ tilt q (wordPos w i) ∧ tilt q (wordPos w i) ≤ B+32) : False := by
  have hm : (wordDrift P w).1 = 3 := by rw [hd]; cases q <;> rfl
  have hv : tilt q (wordDrift P w) = 0 := by rw [hd]; cases q <;> rfl
  have := tab.word_clock hc q (by omega) hv B hs
  omega

end LangtonsAnt.Oblique.Eleven
