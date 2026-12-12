import FrontFlux

/-!
# Local form of the first-crossing flux law

Write C(r) for the number of attempts along the edge between r-1 and r.
Away from the exit Y, the discrete difference C(r)-C(r+1) is just the
signed black bit at r. At the exit it has the exceptional value +1 or -2.
Thus the residual column and its edge histogram determine each other.
-/

namespace LangtonsAnt.FrontFlux

private theorem residue_sub (b : Board) (X Y : Int) (rows : List Int)
    (f g : Int → Int) :
    residue b X Y (fun y => f y - g y) rows =
      residue b X Y f rows - residue b X Y g rows := by
  induction rows with
  | nil => rfl
  | cons y rows ih =>
    simp only [residue,List.map_cons,List.sum_cons,signed] at ih ⊢
    rw [ih]
    repeat' first | split | omega

private theorem residue_zero (b : Board) (X Y : Int) (rows : List Int) :
    residue b X Y (fun _ => 0) rows = 0 := by
  induction rows with
  | nil => rfl
  | cons y rows ih => simp [residue,signed] at ih ⊢; exact ih

private theorem point_mass {b : Board} {X Y r : Int} {rows : List Int}
    (hn : rows.Nodup) :
    residue b X Y (fun y => if y = r then 1 else 0) rows =
      if r ∈ rows ∧ b (X,r) = true then signed Y (fun _ => 1) r else 0 := by
  induction rows with
  | nil => simp [residue]
  | cons y rows ih =>
    obtain ⟨hny,hns⟩ := List.nodup_cons.mp hn
    have ht := ih hns
    unfold residue at ht ⊢
    rw [List.map_cons,List.sum_cons,ht]
    by_cases he : y = r
    · subst y
      simp [hny,signed]
    · simp [he,Ne.symm he,signed]

private theorem cut_gradient (b : Board) (X Y r : Int) (rows : List Int)
    (hn : rows.Nodup) (hc : Covers b X rows) :
    residue b X Y (cut Y r) rows - residue b X Y (cut Y (r+1)) rows =
      (if b (X,r) then signed Y (fun _ => 1) r else 0) -
      (if r = Y then residue b X Y (fun _ => 1) rows else 0) := by
  have h : (fun y => cut Y r y - cut Y (r+1) y) =
      (fun y => (if y = r then (1:Int) else 0) - (if r = Y then 1 else 0)) := by
    funext y
    unfold cut
    repeat' first | split | omega
  rw [← residue_sub,h,residue_sub,point_mass hn]
  by_cases he : r = Y
  · simp only [he,↓reduceIte]
    cases hb : b (X,Y) with
    | false => simp
    | true => simp [hc Y hb]
  · simp only [ite_eq_right he,residue_zero]
    cases hb : b (X,r) with
    | false => simp
    | true => simp [hc r hb]

namespace Crossing

variable {s : State} {n : Nat} {X Y : Int}

/-- Local difference law, including the defect at the final row. -/
theorem gradient (h : Crossing s n X Y) (r : Int) :
    (edgeCount s n X r : Int) - edgeCount s n X (r+1) =
      (if (run s n).board (X,r) then signed Y (fun _ => 1) r else 0) -
      (if r = Y then (if (run s n).board (X,Y) then -2 else 2) else 0) := by
  obtain ⟨rows,hn,hc⟩ := h.support
  rw [← h.cut_flux hn hc,← h.cut_flux hn hc,cut_gradient _ _ _ _ _ hn hc,h.imbalance hn hc]

theorem at_exit (h : Crossing s n X Y) :
    (edgeCount s n X Y : Int) - edgeCount s n X (Y+1) =
      if (run s n).board (X,Y) then 1 else -2 := by
  rw [h.gradient]
  cases (run s n).board (X,Y) <;> simp [signed]

theorem off_exit (h : Crossing s n X Y) {r : Int} (hr : r ≠ Y) :
    (edgeCount s n X r : Int) - edgeCount s n X (r+1) =
      if (run s n).board (X,r) then (if (r-Y)%2 = 0 then -1 else 1) else 0 := by
  rw [h.gradient]
  simp [signed,hr]

theorem recover_black (h : Crossing s n X Y) (r : Int) :
    (run s n).board (X,r) = true ↔
      if r = Y then edgeCount s n X (r+1) < edgeCount s n X r
      else edgeCount s n X (r+1) ≠ edgeCount s n X r := by
  by_cases he : r = Y
  · subst r
    have hd := h.at_exit
    cases hb : (run s n).board (X,Y) <;> simp [hb] at hd ⊢ <;> omega
  · have hd := h.off_exit he
    cases hb : (run s n).board (X,r) <;> simp [hb,he] at hd ⊢ <;>
      repeat' first | split at hd | omega

end Crossing

private theorem cut_le {s : State} {n : Nat} {X a b c : Int}
    (ha : a < b) (hb : b < c) :
    edgeCount s n X a + edgeCount s n X b + edgeCount s n X c ≤ attempts s n X := by
  unfold edgeCount attempts hits
  generalize List.range n = is
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.countP_cons,Bool.and_eq_true,decide_eq_true_eq,Bool.and_true] at ih ⊢
    cases he : attempt X (run s i) <;> simp only [Bool.false_eq_true, false_and,
      true_and,↓reduceIte] <;> repeat' first | split | omega

private theorem positive {b : Board} {X Y : Int} {rows : List Int} {f : Int → Int}
    (h : 0 < residue b X Y f rows) : ∃ y, b (X,y) = true ∧ 0 < signed Y f y := by
  induction rows with
  | nil => contradiction
  | cons y rows ih =>
    unfold residue at h
    rw [List.map_cons,List.sum_cons] at h
    by_cases he : b (X,y) = true ∧ 0 < signed Y f y
    · exact ⟨y,he⟩
    apply ih
    unfold residue
    split at h
    · rename_i hy
      have hs : ¬ 0 < signed Y f y := fun hu => he ⟨hy,hu⟩
      omega
    · omega

namespace Crossing

variable {s : State} {n : Nat} {X Y : Int}

theorem black_edges (h : Crossing s n X Y) (hb : (run s n).board (X,Y) = true) :
    1 ≤ edgeCount s n X (Y-1) ∧ 1 ≤ edgeCount s n X Y := by
  have he := h.at_exit
  simp [hb] at he
  have hg := h.off_exit (show Y-1 ≠ Y by omega)
  rw [show Y-1+1=Y by omega,ite_eq_right (show ¬ (Y-1-Y)%2=0 by omega)] at hg
  split at hg <;> omega

theorem white_edges (h : Crossing s n X Y) (hb : (run s n).board (X,Y) = false) :
    2 ≤ edgeCount s n X (Y+1) ∧ 1 ≤ edgeCount s n X (Y+2) ∧ 1 ≤ edgeCount s n X (Y+3) := by
  have he := h.at_exit
  simp [hb] at he
  have hg := h.off_exit (show Y+1 ≠ Y by omega)
  have hj := h.off_exit (show Y+2 ≠ Y by omega)
  rw [show Y+1+1=Y+2 by omega,ite_eq_right (show ¬ (Y+1-Y)%2=0 by omega)] at hg
  rw [show Y+2+1=Y+3 by omega,ite_eq_left (show (Y+2-Y)%2=0 by omega)] at hj
  split at hg <;> split at hj <;> omega

/-- A black endpoint forces another black cell at least two rows below. -/
theorem black_spread (h : Crossing s n X Y) (hb : (run s n).board (X,Y) = true) :
    ∃ y, (run s n).board (X,y) = true ∧ y ≤ Y-2 ∧ (y-Y)%2 = 0 := by
  obtain ⟨rows,hn,hc⟩ := h.support
  have hm : 0 < residue (run s n).board X Y (cut Y (Y-1)) rows := by
    rw [h.cut_flux hn hc]
    have := (h.black_edges hb).1
    omega
  obtain ⟨y,hy,hs⟩ := positive hm
  refine ⟨y,hy,?_⟩
  unfold signed cut at hs
  repeat' first | split at hs | omega

/-- A white endpoint forces a black cell at least three rows above. -/
theorem white_spread (h : Crossing s n X Y) (hb : (run s n).board (X,Y) = false) :
    ∃ y, (run s n).board (X,y) = true ∧ Y+3 ≤ y ∧ (y-Y)%2 = 1 := by
  obtain ⟨rows,hn,hc⟩ := h.support
  have hm : 0 < residue (run s n).board X Y (cut Y (Y+3)) rows := by
    rw [h.cut_flux hn hc]
    have := (h.white_edges hb).2.2
    omega
  obtain ⟨y,hy,hs⟩ := positive hm
  refine ⟨y,hy,?_⟩
  unfold signed cut at hs
  repeat' first | split at hs | omega

theorem white_attempts (h : Crossing s n X Y) (hb : (run s n).board (X,Y) = false) :
    4 ≤ attempts s n X := by
  have := h.white_edges hb
  have := cut_le (s := s) (n := n) (X := X)
    (show Y+1 < Y+2 by omega) (show Y+2 < Y+3 by omega)
  omega

theorem two_attempts (h : Crossing s n X Y) : 2 ≤ attempts s n X := by
  cases hb : (run s n).board (X,Y) with
  | false => have := h.white_attempts hb; omega
  | true =>
    have := h.black_edges hb
    have := cut_le (s := s) (n := n) (X := X)
      (show Y-1 < Y by omega) (show Y < Y+1 by omega)
    omega

theorem duration (h : Crossing s n X Y) : 6 ≤ n := by
  have := h.two_attempts
  have := h.attempt_bound
  omega

end Crossing
end LangtonsAnt.FrontFlux
