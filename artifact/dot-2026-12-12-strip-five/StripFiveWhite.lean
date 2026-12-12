import StripFiveInk
import Highway

/-!
# Five white columns: the 55-position bound is sharp

It suffices that all inspected cells were initially white. The
trajectory from an all-white board has x-diameter five by time 55,
regardless of its initial heading.
-/

namespace LangtonsAnt.StripFive

private def clean (d : Direction) : State := ⟨fun _ => false,(0,0),d⟩

private theorem diameter (d : Direction) :
    ∃ a b : Nat, a≤55 ∧ b≤55 ∧ (run (clean d) a).pos.1+5=(run (clean d) b).pos.1 := by
  cases d with
  | north => exact ⟨21,55,by decide,by decide,by decide +kernel⟩
  | east => exact ⟨36,6,by decide,by decide,by decide +kernel⟩
  | south => exact ⟨55,21,by decide,by decide,by decide +kernel⟩
  | west => exact ⟨6,36,by decide,by decide,by decide +kernel⟩

theorem inspected_black {s : State} {X : Int} (hb : Band X s 55) :
    ∃ i, i<55 ∧ s.board (run s i).pos=true := by
  let t := translate s.pos (clean s.dir)
  by_cases h : ∀ i, i<55 → s.board (run s i).pos=false
  · have he : ∀ i, i≤55 → (run s i).pos=(run t i).pos := by
      apply StripFour.replay_on_queries
      · simp [t,translate,clean,addPoint]
      · rfl
      · exact h
    obtain ⟨a,b,ha,hb',hd⟩ := diameter s.dir
    have h₀ := hb a ha
    have h₁ := hb b hb'
    rw [he a ha] at h₀
    rw [he b hb'] at h₁
    simp only [t,translate_run] at h₀ h₁
    simp only [translate,addPoint] at h₀ h₁
    omega
  obtain ⟨i,hi⟩ := Classical.not_forall.mp h
  refine ⟨i,by omega,?_⟩
  cases he : s.board (run s i).pos
  · exact False.elim (hi (fun _ => he))
  · rfl

theorem escape_white (s : State) (X : Int)
    (hc : ∀ q : Point, X≤q.1 → q.1≤X+4 → s.board q=false) :
    ∃ i, i≤55 ∧ ((run s i).pos.1<X ∨ X+4<(run s i).pos.1) := by
  by_cases hb : Band X s 55
  · obtain ⟨i,hi,he⟩ := inspected_black hb
    rw [hc _ (hb i (by omega)).1 (hb i (by omega)).2] at he
    contradiction
  obtain ⟨i,hi⟩ := Classical.not_forall.mp hb
  exact ⟨i,by omega,by omega⟩

theorem white_sharp :
    ∃ s : State, (∀ q, s.board q=false) ∧
      (∀ i, i<55 → 0≤(run s i).pos.1 ∧ (run s i).pos.1≤4) ∧ (run s 55).pos.1=5 := by
  let s : State := ⟨fun _ => false,(3,0),.north⟩
  have h : ∀ i : Fin 55, 0≤(run s i).pos.1 ∧ (run s i).pos.1≤4 := by
    unfold s
    decide +kernel
  exact ⟨s,fun _ => rfl,fun i hi => h ⟨i,hi⟩,by unfold s; decide +kernel⟩

end LangtonsAnt.StripFive
