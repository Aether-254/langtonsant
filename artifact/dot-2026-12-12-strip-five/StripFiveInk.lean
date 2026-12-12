import StripFiveSupport
import StripFourInkBound

/-!
# Five-column time bound from *queried*, initially black rows

Neither the unqueried part of the board nor the initial row costs
anything. Counting the same row many times is unnecessary.
-/

namespace LangtonsAnt.StripFive

variable {X : Int} {s : State} {n : Nat} {rows : List Int}

def budget (m : Nat) : Nat := 96*(m*m)+448*m+514

private theorem budget_eq (m : Nat) :
    24*((4*m+9)*(4*m+9)/4) + 4*(4*m+9) = budget m+2 := by
  simp only [budget,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm m 4 m]
  omega

theorem initial_row_budget
    (hb : ∀ i, i<n → X≤(run s i).pos.1 ∧ (run s i).pos.1≤X+4)
    (hc : ∀ i, i+1<n → s.board (run s i).pos=true →
      (run s i).pos.2≠s.pos.2 → (run s i).pos.2∈rows) :
    n ≤ budget rows.length := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    let t : State :=
      { s with board := fun q => if q.2∈s.pos.2::rows then s.board q else false }
    have he : ∀ i, i≤n → (run s i).pos=(run t i).pos := by
      apply StripFour.replay_on_queries (s:=s) (t:=t) rfl rfl
      intro i hi
      by_cases h : (run s i).pos.2∈s.pos.2::rows
      · simp only [t,ite_eq_left h]
      have hw : s.board (run s i).pos=false := by
        cases hx : s.board (run s i).pos
        · rfl
        · rw [List.mem_cons,not_or] at h
          exact False.elim (h.2 (hc i (by omega) hx h.1))
      simp only [t,ite_eq_right h,hw]
    have ht : Band X t n := by
      intro i hi
      rw [←he i hi]
      exact hb _ (by omega)
    have hs : Support.Cover false X t (t.pos.2::rows) := by
      intro x y _ _ h
      change y∈s.pos.2::rows
      by_cases hm : y∈s.pos.2::rows
      · exact hm
      · simp only [t,ite_eq_right hm,ne_eq,not_true_eq_false] at h
    obtain ⟨B,hr⟩ := Support.spread ht hs
    have h := rectangle (s:=t) (X:=X) (B:=B) (n:=n+1) (H:=4*rows.length+9) (by omega)
      (fun i hi => ht i (by omega)) (fun i hi => hr i (by omega))
    rw [budget_eq] at h
    omega

def initial_rows (s : State) (n : Nat) : List Int :=
  (((StripFour.initial_hits s n).map Prod.snd).filter (fun y => y != s.pos.2)).eraseDups

theorem initial_rows_bound
    (hb : ∀ i, i<n → X≤(run s i).pos.1 ∧ (run s i).pos.1≤X+4) :
    n ≤ budget (initial_rows s n).length := by
  apply initial_row_budget hb
  intro i hi h hne
  rw [initial_rows,List.mem_eraseDups,List.mem_filter]
  refine ⟨List.mem_map.mpr ⟨(run s i).pos,?_,rfl⟩,by simpa using hne⟩
  rw [StripFour.initial_hits,List.mem_eraseDups,List.mem_filter]
  exact ⟨List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩,h⟩

theorem escape_black (s : State) (X : Int)
    (hc : ∀ q : Point, X≤q.1 → q.1≤X+4 → s.board q=true → q.2≠s.pos.2 → q.2∈rows) :
    ∃ i, i≤budget rows.length ∧ ((run s i).pos.1<X ∨ X+4<(run s i).pos.1) := by
  let N := budget rows.length
  by_cases hb : ∀ i, i<N+1 → X≤(run s i).pos.1 ∧ (run s i).pos.1≤X+4
  · have ht := initial_row_budget (rows:=rows) hb
      (fun i hi => hc _ (hb i (by omega)).1 (hb i (by omega)).2)
    unfold N at ht
    omega
  obtain ⟨i,hi⟩ := Classical.not_forall.mp hb
  unfold N at hi
  exact ⟨i,by omega,by omega⟩

end LangtonsAnt.StripFive
