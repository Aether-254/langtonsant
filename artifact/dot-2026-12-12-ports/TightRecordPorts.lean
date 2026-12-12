import Corner

/-!
For span-ten strips the two one-sided corner lemmas prune the actual
first-entry alphabet of every sufficiently distant cut. No recurrence,
periodicity, or primitive drift assumption is used.
-/

namespace LangtonsAnt.WhiteBarrier.RecordCorner

/-- At time t the trajectory first reaches the indicated line. -/
def First (s : State) (u : Bool) (X : Int) (t : Nat) : Prop :=
  coord u (run s t).pos = X ∧ ∀ j, j < t → coord u (run s j).pos < X

private theorem virgin (s : State) (u : Bool) (hf : FiniteSupport s.board) :
    ∃ A : Int, coord u s.pos < A ∧ ∀ p : Point, A ≤ coord u p → s.board p = false := by
  obtain ⟨cells,hcells⟩ := hf
  have le : ∃ a : Int, ∀ p ∈ cells, coord u p < a := by
    clear hcells
    induction cells with
    | nil => exact ⟨0,by simp⟩
    | cons q qs ih =>
      obtain ⟨a,ha⟩ := ih
      refine ⟨max (coord u q+1) a, ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with h | h
      · subst p; omega
      · have := ha p h; omega
  obtain ⟨a,ha⟩ := le
  refine ⟨max (coord u s.pos+1) a, by omega, ?_⟩
  intro p hp
  cases hb : s.board p with
  | false => rfl
  | true => have := ha p (hcells p hb); omega

def arrival (u : Bool) : Direction := if u then .south else .east

private theorem first_dir {s : State} {u : Bool} {X : Int} {t : Nat}
    (hh : coord u s.pos < X) (ht : First s u X t) : (run s t).dir = arrival u := by
  obtain ⟨hp,hp'⟩ := ht
  cases t with
  | zero => rw [run_zero] at hp; omega
  | succ t =>
    have hpre := hp' t (by omega)
    have hm : (run s (t+1)).pos = move (run s t).pos (run s (t+1)).dir := rfl
    rw [hm] at hp
    cases u <;> cases hd : (run s (t+1)).dir <;>
      rw [hd] at hp <;> simp only [coord,move,arrival,Bool.false_eq_true,↓reduceIte] at hp hpre ⊢ <;>
      first | rfl | omega

private theorem fresh_line {s : State} {u : Bool} {X : Int} {t : Nat}
    (hw : ∀ p, X ≤ coord u p → s.board p = false)
    (ht : First s u X t) :
    ∀ p, coord u p = X → (run s t).board p = false := by
  intro p hp
  have hall (j : Nat) (hj : j ≤ t) : (run s j).board p = false := by
    induction j with
    | zero => exact hw p (by omega)
    | succ j ih =>
      have hn := ht.2 j hj
      have hne : p ≠ (run s j).pos := by intro e; rw [← e] at hn; omega
      change flip (run s j).board (run s j).pos p = false
      rw [flip_other _ hne]
      exact ih (by omega)
  exact hall t (by omega)

/-- The two immediate turns are forced: E→S→W, or S→W→N.
On the second step the ant has already returned over the cut. -/
def Retreat (s : State) (u : Bool) (X : Int) (t : Nat) : Prop :=
  (run s t).dir = arrival u ∧ readColor s t = false ∧ readColor s (t+1) = false ∧
  (run s (t+1)).dir = (arrival u).right ∧ (run s (t+2)).dir = (arrival u).right.right ∧
  coord u (run s (t+1)).pos = X ∧ coord u (run s (t+2)).pos = X-1

private theorem two_turns {s : State} {u : Bool} {X : Int} {t : Nat}
    (hh : coord u s.pos < X) (ht : First s u X t)
    (hw : ∀ p, X ≤ coord u p → s.board p = false) :
    Retreat s u X t := by
  have hd := first_dir hh ht
  have hvir := fresh_line hw ht
  have h0 : readColor s t = false := hvir _ ht.1
  have hd1 : (run s (t+1)).dir = (arrival u).right := by
    change turn (readColor s t) (run s t).dir = _
    rw [hd,h0]
    rfl
  have hp1 : (run s (t+1)).pos = move (run s t).pos (arrival u).right := by
    rw [← hd1]; rfl
  have hx := ht.1
  have hx1 : coord u (run s (t+1)).pos = X := by
    rw [hp1]
    cases u <;> exact hx
  have h1 : readColor s (t+1) = false := by
    have hne : (run s (t+1)).pos ≠ (run s t).pos := by
      rw [hp1]
      cases u <;> simp [arrival,move,Direction.right,Prod.ext_iff] <;> omega
    change flip (run s t).board (run s t).pos (run s (t+1)).pos = false
    rw [flip_other _ hne]
    exact hvir _ hx1
  have hd2 : (run s (t+2)).dir = (arrival u).right.right := by
    change turn (readColor s (t+1)) (run s (t+1)).dir = _
    rw [hd1,h1]
    rfl
  refine ⟨hd,h0,h1,hd1,hd2,hx1,?_⟩
  have hp2 : (run s (t+2)).pos = move (run s (t+1)).pos (run s (t+2)).dir := rfl
  rw [hp2,hd2]
  cases u <;> simp only [arrival,coord,Direction.right,move,Bool.false_eq_true,↓reduceIte] at hx1 ⊢ <;> omega

theorem remote_record (s : State) (hf : FiniteSupport s.board) (u : Bool) (B : Int)
    (ha : (B+1)%2 = axisParity s) (hh : ∀ j, 0 ≤ depth u B (run s j).pos) :
    ∃ A : Int, ∀ X : Int, A ≤ X → ∀ t, First s u X t →
      threshold u ≤ depth u B (run s t).pos ∧ Retreat s u X t := by
  obtain ⟨A,hA,hw⟩ := virgin s u hf
  refine ⟨A+span u,?_⟩
  intro X hX t ht
  have hpos : 0 < span u := by cases u <;> decide
  refine ⟨record_bound s u X B ha (by omega) ?_ t (by have := ht.1; omega) ht.2 (fun j _ => hh j),
    two_turns (by omega) ht (fun p hp => hw p (by omega))⟩
  intro p hp
  obtain ⟨_,hl,hh'⟩ := hp
  exact hw _ (by omega)

def Port (u : Bool) (h : Int) : Prop :=
  if u then h = 1 ∨ h = 3 ∨ h = 5 else h = 4 ∨ h = 6 ∨ h = 8 ∨ h = 10

/-- On all sufficiently far east and south cuts, these are the remaining
possible first-entry heights, in the common coordinate weight - B. -/
theorem tight_record_ports (s : State) (hf : FiniteSupport s.board) (B : Int)
    (hs : ∀ j, B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B+10)
    (u : Bool) :
    ∃ A : Int, ∀ X : Int, A ≤ X → ∀ t, First s u X t →
      Port u (weight (run s t).pos - B) ∧ Retreat s u X t := by
  have ha := tight_strip_axis s hf B 0 (fun j _ => hs j)
  let L := if u then B+10 else B
  have ha' : (L+1)%2 = axisParity s := by dsimp [L]; split <;> omega
  have hh : ∀ j, 0 ≤ depth u L (run s j).pos := by
    intro j
    have := hs j
    cases u <;> simp [depth,L] <;> omega
  obtain ⟨A,hA⟩ := remote_record s hf u L ha' hh
  refine ⟨A,?_⟩
  intro X hX t ht
  obtain ⟨hdepth,hr⟩ := hA X hX t ht
  refine ⟨?_,hr⟩
  have hpar := ha.trans (axisParity_run s t).symm
  unfold axisParity at hpar
  rw [hr.1] at hpar
  have := hs t
  cases u <;> simp [Port,threshold,depth,L,arrival,Direction.horizontal] at hdepth hpar ⊢ <;> omega

#print axioms masks_closed
#print axioms record_bound
#print axioms remote_record
#print axioms tight_record_ports

end LangtonsAnt.WhiteBarrier.RecordCorner
