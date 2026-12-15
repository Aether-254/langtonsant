import AxialPressure

namespace LangtonsAnt.AxialRails
open TwoCellAxial Search

variable (h14 : Stream.Closed (Stream.start true root 4 14))
variable (h21 : Stream.Closed (Stream.start false root 2 21))
include h14 h21

variable {P : Nat} {w : Nat → Bool}

theorem word_width_cost_of_caps (h : ConsistentWord P w) (hd : wordDrift P w = (2,0))
    {i j : Nat} (hi : i < P) (hj : j < P) :
    8*((wordPos w j).2 - (wordPos w i).2)+80 ≤ (P:Int) := by
  obtain ⟨l,u,hs,hl,hu,hp,_⟩ := cut_frame_nine h hd
  have he := frame_width_cost_of_caps h14 h21 h hd (by omega : u-l≥8) hl hu hp
  have hor (y : Int) (hy : 0 < nCnt P w y) : l ≤ y ∧ y < u := by
    have hx := hp l (by omega) (by omega)
    by_cases ha : y < l-1
    · have := positive_between h hd hy hx ha (show l-1<l by omega); omega
    by_cases hb : u < y
    · have := positive_between h hd hx hy (show l<u by omega) hb; omega
    by_cases hc : y = l-1
    · rw [hc] at hy; omega
    by_cases hf : y = u
    · rw [hf] at hy; omega
    omega
  have bound (n : Nat) (hn : n < P) :
      l ≤ (wordPos w n).2 ∧ (wordPos w n).2 ≤ u := by
    let y := (wordPos w n).2
    have hd' : 0 < hCnt P w y := by
      by_cases hq : n%2=0
      · exact List.length_pos_of_mem ((mem_QList hd).2 ⟨hn,rfl,hq⟩)
      rw [← CList_length_eq_hCnt h.1 hd]
      exact List.length_pos_of_mem ((mem_CList hd).2 ⟨hn,rfl,by omega⟩)
    rw [hCnt_eq_nCnt_pred_add_nCnt h.1 hd] at hd'
    change l ≤ y ∧ y ≤ u
    by_cases hz : 0 < nCnt P w y
    · have := hor _ hz; omega
    have := hor (y-1) (by omega)
    omega
  have := bound i hi
  have := bound j hj
  omega

variable {s : State} {T : Nat}

private theorem aligned_cost_of_caps (hf : FiniteSupport s.board) (hp : 0 < P)
    (hh : HighwayFrom s 0 P (2,0)) (hs : s.dir = .north) (i j : Nat) :
    8*((run s j).pos.2 - (run s i).pos.2)+80 ≤ (P:Int) := by
  let t := translate (negPoint s.pos) s
  have ht : HighwayFrom t 0 P (2,0) := hh.translate _
  have ho : t.pos = (0,0) := by simp [t,translate,negPoint,addPoint] <;> omega
  have hu : t.dir = .north := hs
  have hc : ConsistentWord P (readColor t) := by
    simpa only [Nat.zero_add] using periodic_tail_consistent_at_start
      (finiteSupport_translate hf (negPoint s.pos)) hp ht
  have hcost := word_width_cost_of_caps h14 h21 hc (ht.word_drift ho hu) (Nat.mod_lt i hp) (Nat.mod_lt j hp)
  have coord (n : Nat) : (wordPos (readColor t) (n%P)).2 = (run s n).pos.2-s.pos.2 := by
    rw [wordPos_reads ho hu]
    have he := congrArg Prod.snd (ht.word_position n)
    simp only [addPoint,scalePoint,Int.mul_zero,Int.add_zero] at he
    rw [← he]
    unfold t
    rw [translate_run]
    simp only [translate,negPoint,addPoint]
    omega
  rw [coord,coord] at hcost
  omega

theorem east_tail_width_cost_of_caps (hf : FiniteSupport s.board) (hp : 0 < P)
    (hh : HighwayFrom s T P (2,0)) {i j : Nat} (hi : T ≤ i) (hj : T ≤ j) :
    8*((run s j).pos.2 - (run s i).pos.2)+80 ≤ (P:Int) := by
  have hc := periodic_tail_consistent_at_start hf hp hh
  obtain ⟨a,ha,hdir⟩ := UnitDiagonal.ConsistentWord.exists_phase_dir hc hp
    (inverseRotation (run s T).dir)
  have hstart : (run s (T+a)).dir = .north := by
    rw [UnitDiagonal.run_dir_wordTrace,hdir]
    cases (run s T).dir <;> rfl
  have ht : HighwayFrom (run s (T+a)) 0 P (2,0) := by
    intro n _
    simpa only [← run_add,Nat.add_assoc] using hh (T+a+n) (by omega)
  have coord (n : Nat) (hn : T ≤ n) :
      (run (run s (T+a)) (n+P-(T+a))).pos.2 = (run s n).pos.2 := by
    rw [← run_add,show T+a+(n+P-(T+a)) = n+P by omega,(hh n hn).1]
    simp
  have hcst := aligned_cost_of_caps h14 h21 (finiteSupport_run s hf (T+a)) hp ht hstart
    (i+P-(T+a)) (j+P-(T+a))
  rw [coord i hi,coord j hj] at hcst
  exact hcst

/-- Every pair of times in a two-cell axial periodic tail obeys the
same transverse distance estimate, in all four axial directions. -/
theorem periodic_tail_width_cost_of_caps (hf : FiniteSupport s.board) (hp : 0 < P)
    {v : Point} (hv : TwoCellAxialDrift v) (hh : HighwayFrom s T P v)
    {i j : Nat} (hi : T ≤ i) (hj : T ≤ j) :
    8*(if v.2=0 then ((run s j).pos.2-(run s i).pos.2).natAbs
      else ((run s j).pos.1-(run s i).pos.1).natAbs)+80 ≤ P := by
  obtain ⟨r,hr⟩ := exists_rotate_of_twoCellAxial hv
  have hrot : HighwayFrom (rotateState (inverseRotation r) s) T P (2,0) := by
    have hx := hh.rotate (inverseRotation r)
    rw [← hr,rotatePoint_inverse] at hx
    exact hx
  have ht := finiteSupport_rotate hf (inverseRotation r)
  have h₁ := east_tail_width_cost_of_caps h14 h21 ht hp hrot hi hj
  have h₂ := east_tail_width_cost_of_caps h14 h21 ht hp hrot hj hi
  rw [← hr]
  simp only [rotate_run] at h₁ h₂
  cases r <;> simp [rotateState,inverseRotation,rotatePoint] at h₁ h₂ ⊢ <;> omega

#print axioms word_width_cost_of_caps
#print axioms periodic_tail_width_cost_of_caps

end LangtonsAnt.AxialRails
