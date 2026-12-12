import StripRow
import TimeReversal

/-!
# Occupancy and duration of a three-column strip

Time reversal changes the axis class and reverses exactly the visited
cells. Thus the middle-cell bound holds for both parities of a row.
In any four steps confined to three columns, exactly two positions
are central. Summing the row bounds gives a linear duration estimate,
for any starting board, with no entrance or exit restrictions.
-/

namespace LangtonsAnt.StripRow
open TimeReversal

variable {X Y B : Int} {lo hi : Bool} {s : State} {n H : Nat}

def backward (s : State) (n : Nat) : State := reverseC (run s (n-1))

theorem backward_pos (s : State) {i : Nat} (h : i<n) :
    (run (backward s n) i).pos = (run s (n-1-i)).pos := by
  have he := run_reverseC_run s (n-1-i) i
  rw [show n-1-i+i=n-1 by omega] at he
  rw [backward,he]
  rfl

theorem backward_axis (s : State) (n : Nat) : axisParity (backward s n) ≠ axisParity s := by
  intro he
  exact reverseC_axis_ne _ (he.trans (axisParity_run s (n-1)).symm)

theorem Band.backward_band (h : Band X s n) : Band X (backward s n) n := by
  intro i hi
  rw [backward_pos s hi]
  exact h _ (by omega)

theorem Open.backward_open (h : Open Y lo hi s n) : Open Y lo hi (backward s n) n := by
  intro i hi'
  rw [backward_pos s hi']
  exact h _ (by omega)

theorem score_backward (X Y : Int) (s : State) (n : Nat) :
    score X Y (backward s n) n = score X Y s n := by
  have hr : (List.range n).reverse = (List.range n).map (fun i => n-1-i) := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp [List.getElem_reverse]
  unfold score
  conv => rhs; rw [← List.length_reverse,← List.filter_reverse,hr,List.filter_map,List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro i hi
  simp only [Function.comp_apply,backward_pos s (List.mem_range.mp hi)]

theorem score_bound (hb : Band X s n) (ho : Open Y lo hi s n) :
    score X Y s n ≤ quota lo hi := by
  by_cases ha : axisParity s = (X+Y)%2
  · exact aligned_score ha hb ho
  rw [← score_backward]
  apply aligned_score _ hb.backward_band ho.backward_open
  have := backward_axis s n
  unfold axisParity at *
  omega

/-- Every middle cell of a three-column strip is visited at most five
times before leaving it, independently of the board and entrance pose. -/
theorem middle_five (hb : Band X s n) (Y : Int) : score X Y s n ≤ 5 := by
  exact score_bound (lo:=true) (hi:=true) hb (by intro i hi u _; cases u <;> rfl)

theorem middle_bottom (hb : Band X s n) (hl : ∀ i, i<n → Y ≤ (run s i).pos.2) :
    score X Y s n ≤ 3 := by
  apply score_bound (lo:=false) (hi:=true) hb
  intro i hi u he
  cases u with
  | false => have := hl i hi; change (run s i).pos.2=Y-1 at he; omega
  | true => rfl

theorem middle_top (hb : Band X s n) (hh : ∀ i, i<n → (run s i).pos.2 ≤ Y) :
    score X Y s n ≤ 3 := by
  apply score_bound (lo:=true) (hi:=false) hb
  intro i hi u he
  cases u with
  | false => rfl
  | true => have := hh i hi; change (run s i).pos.2=Y+1 at he; omega

def mass (X : Int) (s : State) : Nat → Nat
  | 0 => 0
  | n+1 => mass X s n + if (run s n).pos.1=X then 1 else 0

def above (X B : Int) (s : State) : Nat → Nat
  | 0 => 0
  | n+1 => above X B s n + if (run s n).pos.1=X ∧ B ≤ (run s n).pos.2 then 1 else 0

theorem score_succ (X Y : Int) (s : State) (n : Nat) :
    score X Y s (n+1) = score X Y s n + if (run s n).pos=(X,Y) then 1 else 0 := by
  rw [score_add,score_single]

theorem above_split (X B : Int) (s : State) (n : Nat) :
    above X B s n = score X B s n + above X (B+1) s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [above,score_succ,above,ih]
    simp only [Prod.ext_iff]
    split <;> split <;> split <;> omega

theorem above_empty (h : ∀ i, i<n → (run s i).pos.2 < B) : above X B s n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := h n (by omega)
    rw [above,ih (fun i hi => h i (by omega)),ite_eq_right (by omega)]

theorem above_all (h : ∀ i, i<n → B ≤ (run s i).pos.2) :
    above X B s n = mass X s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [above,mass,ih (fun i hi => h i (by omega))]
    simp [h n (by omega)]

theorem mass_cap (hb : Band X s n) (H : Nat)
    (hh : ∀ i, i<n → (run s i).pos.2 ≤ B+H) : above X B s n ≤ 5*H+3 := by
  induction H generalizing B with
  | zero =>
    simp only [Int.natCast_zero,Int.add_zero] at hh
    rw [above_split,above_empty (B:=B+1) (fun i hi => by have := hh i hi; omega)]
    have := middle_top hb hh
    omega
  | succ H ih =>
    have hm := ih (B:=B+1) (fun i hi => by have := hh i hi; omega)
    rw [above_split]
    have := middle_five hb B
    omega

private theorem two_moves (s : State) :
    (run s 2).pos.1 = s.pos.1+1 ∨ (run s 2).pos.1 = s.pos.1-1 := by
  have he : (run s 2).pos =
      move (move s.pos (turn (s.board s.pos) s.dir))
        (turn (readColor s 1) (turn (s.board s.pos) s.dir)) := rfl
  rw [he]
  cases s.dir <;> cases s.board s.pos <;> cases readColor s 1 <;> first | left; rfl | right; rfl

private theorem paired (hb : Band X s n) (i : Nat) (hi : i+2<n) :
    (if (run s i).pos.1=X then 1 else 0) +
    (if (run s (i+2)).pos.1=X then 1 else 0) = (1:Nat) := by
  have h₁ := hb i (by omega)
  have h₂ := hb (i+2) hi
  have he := two_moves (run s i)
  rw [← run_add] at he
  split <;> split <;> omega

theorem mass_lower (hb : Band X s n) : n ≤ 2 * mass X s n + 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hs : n≤2
    · omega
    by_cases ht : n=3
    · subst n
      have hp := paired hb 0 (by omega)
      rw [show 0+2=(2:Nat) by rfl] at hp
      simp only [mass]
      omega
    obtain ⟨k,rfl⟩ : ∃ k, n=k+4 := ⟨n-4,by omega⟩
    have hi := ih k (by omega) (hb.front (by omega))
    have h₁ := paired hb k (by omega)
    have h₂ := paired hb (k+1) (by omega)
    rw [show k+1+2=k+3 by omega] at h₂
    simp only [mass]
    omega

/-- A three-by-H rectangle contains at most 10H−6 consecutive
positions of any classical ant, for H≥2. The count includes both
the first and the last position, and the board need not be finite. -/
theorem rectangle_bound (hb : Band X s n) (hH : 2 ≤ H)
    (hr : ∀ i, i<n → B ≤ (run s i).pos.2 ∧ (run s i).pos.2 < B+H) :
    n+6 ≤ 10*H := by
  have hl := fun i hi => (hr i hi).1
  have h₀ := middle_bottom hb hl
  have h₁ := mass_cap (B:=B+1) hb (H-2)
    (fun i hi => by have := (hr i hi).2; omega)
  have he := above_all (X:=X) hl
  rw [above_split] at he
  have := mass_lower hb
  omega

/-- Consequently, by time 10H−6 at the latest the walk has left
the prescribed rectangle at least once. -/
theorem rectangle_escape (s : State) (X B : Int) (H : Nat) (hH : 2 ≤ H) :
    ∃ i, i ≤ 10*H-6 ∧
      ((run s i).pos.1 < X-1 ∨ X+1 < (run s i).pos.1 ∨
        (run s i).pos.2 < B ∨ B+H ≤ (run s i).pos.2) := by
  by_cases h : ∀ i, i<10*H-5 →
      X-1 ≤ (run s i).pos.1 ∧ (run s i).pos.1 ≤ X+1 ∧
      B ≤ (run s i).pos.2 ∧ (run s i).pos.2 < B+H
  · have hb : Band X s (10*H-5) := fun i hi => ⟨(h i hi).1,(h i hi).2.1⟩
    have := rectangle_bound hb hH (fun i hi => (h i hi).2.2)
    omega
  obtain ⟨i,hi⟩ := Classical.not_forall.mp h
  exact ⟨i,by omega,by omega⟩

end LangtonsAnt.StripRow
