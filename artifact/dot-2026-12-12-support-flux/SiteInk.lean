import SiteBudget
import CrossTen

/-!
# Localization to queried ink strictly within one arm

This fraction is for the set of queried cells, not the time spent
there. Neither arm of the axial cross is required to be fixed in
advance. All counts refer to positions at times strictly below n.
-/

namespace LangtonsAnt.Mouth.Pocket.Ten
open Track (seen leaks Estimate UnitMove)

def trace (s : State) (t : Nat) : Point := (run s t).pos

def rangeSize (s : State) (n : Nat) := (seen (trace s) n).length

def leakage (X Y : Int) (s : State) (n : Nat) :=
  (leaks X Y (trace s) n).length

theorem unit_step (s : State) (i : Nat) : UnitMove (trace s i) (trace s (i+1)) := by
  unfold trace UnitMove
  rw [run_succ]
  simp only [step]
  cases turn ((run s i).board (run s i).pos) (run s i).dir <;>
    simp [move] <;> omega

variable {s : State} {ink cells : List Point} {X Y : Int} {n : Nat}

/-- Initially black cells with x in the vertical arm and y outside
the horizontal arm. Only these can supplement the height charge. -/
def verticalInk (X Y : Int) (s : State) (p : Point) : Bool :=
  s.board p && decide (X≤p.1 ∧ p.1<X+10 ∧ (p.2<Y ∨ Y+10≤p.2))

def horizontalInk (X Y : Int) (s : State) (p : Point) : Bool :=
  s.board p && decide (Y≤p.2 ∧ p.2<Y+10 ∧ (p.1<X ∨ X+10≤p.1))

def armInk (X Y : Int) (s : State) (n : Nat) :=
  ((seen (trace s) n).filter (horizontalInk X Y s)).length +
  ((seen (trace s) n).filter (verticalInk X Y s)).length

private theorem separated (X Y : Int) (s : State) (l : List Point) :
    (l.filter (horizontalInk X Y s)).length + (l.filter (verticalInk X Y s)).length ≤
      (l.filter s.board).length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons p l ih =>
    simp only [List.filter_cons]
    have hh : horizontalInk X Y s p=true → s.board p=true ∧ verticalInk X Y s p=false := by
      simp only [horizontalInk,verticalInk,Bool.and_eq_true,decide_eq_true_eq]
      intro h
      exact ⟨h.1,by rw [decide_eq_false (by omega :
        ¬(X≤p.1 ∧ p.1<X+10 ∧ (p.2<Y ∨ Y+10≤p.2)))];simp⟩
    have hv : verticalInk X Y s p=true → s.board p=true :=
      fun h => (Bool.and_eq_true_iff.mp h).1
    by_cases h : horizontalInk X Y s p=true
    · obtain ⟨hb,hv'⟩ := hh h
      simp [h,hb,hv']
      omega
    · by_cases h' : verticalInk X Y s p=true
      · simp [h,h',hv h']
        omega
      · rw [ite_eq_right h,ite_eq_right h']
        split
        · rw [List.length_cons];omega
        · exact ih

theorem armInk_le (hs : ∀ p, s.board p=true → p∈ink) (X Y : Int) (n : Nat) :
    armInk X Y s n≤ink.length := by
  apply Nat.le_trans (separated X Y s (seen (trace s) n))
  have hd : ((seen (trace s) n).filter s.board).Nodup :=
    (Track.seen_nodup _ _).sublist List.filter_sublist
  exact hd.length_le_of_subset (fun p h => hs p (List.mem_filter.mp h).2)

open Local (beyond)

private theorem estimate_y (X Y : Int) (s : State) (n : Nat) :
    Estimate ((seen (trace s) n).filter (verticalInk X Y s)).length X Y (trace s) n
      Prod.snd := by
  intro rows hc i j hi hj
  let strip := (List.range 10).map fun k : Nat => Y+(k:Int)
  let marked := (seen (trace s) n).filter (verticalInk X Y s)
  let cover := marked.map Prod.snd ++ rows ++ strip
  have hpay : ∀ t, t<n → (run s t).pos.2≠s.pos.2 → paid X 10 s t →
      (run s t).pos.2∈cover := by
    intro t ht _ hp
    apply List.mem_append.mpr
    by_cases hy : (run s t).pos.2<Y ∨ Y+10≤(run s t).pos.2
    · left
      apply List.mem_append.mpr
      by_cases hx : beyond X 10 (run s t).pos
      · exact Or.inr (hc t ht ⟨by unfold beyond at hx;unfold trace;omega,hy⟩)
      · have hblack : s.board (run s t).pos=true := hp.resolve_left hx
        unfold beyond at hx
        left
        refine List.mem_map.mpr ⟨(run s t).pos,List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
        · exact Track.seen_mem.mpr ⟨t,ht,rfl⟩
        · exact Bool.and_eq_true_iff.mpr ⟨hblack,decide_eq_true ⟨by omega,by omega,hy⟩⟩
    · right
      exact List.mem_map.mpr ⟨((run s t).pos.2-Y).toNat,
        List.mem_range.mpr (by omega),by omega⟩
  have h := full_span hpay hi hj
  have hl : cover.length=marked.length+rows.length+10 := by
    simp [cover,strip,Nat.add_assoc]
  change (run s i).pos.2 ≤ (run s j).pos.2 + 20*(marked.length+rows.length) + 241
  omega

private theorem estimate_x (X Y : Int) (s : State) (n : Nat) :
    Estimate ((seen (trace s) n).filter (horizontalInk X Y s)).length X Y (trace s) n
      Prod.fst := by
  intro rows hc i j hi hj
  let strip := (List.range 10).map fun k : Nat => X+(k:Int)
  let marked := (seen (trace s) n).filter (horizontalInk X Y s)
  let cover := marked.map Prod.fst ++ rows ++ strip
  have hpay : ∀ t, t<n → (run (rotateState .west s) t).pos.2≠
        (rotateState .west s).pos.2 → paid (-Y-9) 10 (rotateState .west s) t →
      (run (rotateState .west s) t).pos.2∈cover := by
    intro t ht _ hp
    unfold paid at hp
    rw [rotate_run] at hp ⊢
    simp only [beyond,rotateState,rotatePoint,inverseRotation] at hp ⊢
    apply List.mem_append.mpr
    by_cases hx : (run s t).pos.1<X ∨ X+10≤(run s t).pos.1
    · left
      apply List.mem_append.mpr
      by_cases hy : (run s t).pos.2<Y ∨ Y+10≤(run s t).pos.2
      · exact Or.inr (hc t ht ⟨hx,hy⟩)
      · have hblack : s.board (run s t).pos=true := by
          have hb := hp.resolve_left (by omega)
          simpa using hb
        left
        refine List.mem_map.mpr ⟨(run s t).pos,List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
        · exact Track.seen_mem.mpr ⟨t,ht,rfl⟩
        · exact Bool.and_eq_true_iff.mpr ⟨hblack,decide_eq_true ⟨by omega,by omega,hx⟩⟩
    · right
      exact List.mem_map.mpr ⟨((run s t).pos.1-X).toNat,
        List.mem_range.mpr (by omega),by omega⟩
  have h := full_span hpay hi hj
  rw [rotate_run,rotate_run] at h
  simp only [rotateState,rotatePoint] at h
  have hl : cover.length=marked.length+rows.length+10 := by
    simp [cover,strip,Nat.add_assoc]
  change (run s i).pos.1 ≤ (run s j).pos.1 + 20*(marked.length+rows.length) + 241
  omega

theorem range_cover
    (hc : ∀ i, i<n → exteriorCross X Y (run s i).pos → (run s i).pos∈cells) :
    rangeSize s n ≤ 201*cells.length + 200*armInk X Y s n + 6040 :=
  Track.support_bound (unit_step s) (estimate_x X Y s n) (estimate_y X Y s n) hc

theorem local_bound (s : State) (X Y : Int) (n : Nat) :
    rangeSize s n ≤ 201*leakage X Y s n + 200*armInk X Y s n + 6040 :=
  Track.distinct_bound (unit_step s) (estimate_x X Y s n) (estimate_y X Y s n)

theorem range_bound (hs : ∀ p, s.board p=true → p∈ink) (X Y : Int) (n : Nat) :
    rangeSize s n ≤ 201*leakage X Y s n + 200*ink.length + 6040 := by
  have := local_bound s X Y n
  have := armInk_le hs X Y n
  omega

end LangtonsAnt.Mouth.Pocket.Ten
