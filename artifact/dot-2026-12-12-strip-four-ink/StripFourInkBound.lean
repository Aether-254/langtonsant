import StripFourInkCover

/-!
# Initial black cells actually encountered

Cells never inspected need not count, even if the original board has
infinite support. The endpoint is not inspected in the given segment.
-/

namespace LangtonsAnt.StripFour
open Tariff.Ink

variable {X : Int} {s t : State} {n : Nat} {cells : List Point}

theorem replay_on_queries (hp : s.pos=t.pos) (hd : s.dir=t.dir)
    (hc : ∀ i, i<n → s.board (run s i).pos = t.board (run s i).pos) :
    ∀ i, i≤n → (run s i).pos=(run t i).pos := by
  induction n generalizing s t with
  | zero =>
    intro i hi
    rw [show i=0 by omega]
    exact hp
  | succ n ih =>
    have he : s.board s.pos=t.board s.pos := hc 0 (by omega)
    have hp' : (step s).pos=(step t).pos := by simp only [step,he,←hp,hd]
    have hd' : (step s).dir=(step t).dir := by simp only [step,he,←hp,hd]
    have hc' : ∀ i, i<n → (step s).board (run (step s) i).pos =
        (step t).board (run (step s) i).pos := by
      intro i hi
      have h := hc (1+i) (by omega)
      rw [run_add] at h
      change s.board (run (step s) i).pos=t.board (run (step s) i).pos at h
      change LangtonsAnt.flip s.board s.pos _=LangtonsAnt.flip t.board t.pos _
      simp only [LangtonsAnt.flip,hp,h]
    intro i hi
    cases i with
    | zero => exact hp
    | succ i =>
      rw [Nat.add_comm i 1,run_add,run_add]
      exact ih hp' hd' hc' i (by omega)

/-- Every position before the last is queried. It suffices to cover
the initially black positions among these queries, once each. -/
theorem initial_black_budget
    (hb : ∀ i, i<n → X≤(run s i).pos.1 ∧ (run s i).pos.1≤X+3)
    (hc : ∀ i, i+1<n → s.board (run s i).pos=true → (run s i).pos∈cells) :
    n ≤ 30*cells.length+26 := by
  cases n with
  | zero => omega
  | succ n =>
    let t : State := { s with board := fun p => if p∈cells then s.board p else false }
    have he : ∀ i, i≤n → (run s i).pos=(run t i).pos := by
      apply replay_on_queries (s:=s) (t:=t) rfl rfl
      intro i hi
      by_cases h : (run s i).pos∈cells
      · simp [t,h]
      have hw : s.board (run s i).pos=false := by
        cases hx : s.board (run s i).pos
        · rfl
        · exact False.elim (h (hc i (by omega) hx))
      simp [t,h,hw]
    have ht : Band X t n := by
      intro i hi
      rw [←he i hi]
      exact hb _ (by omega)
    have ha : Cover false X t cells := by
      intro x y _ _ h
      by_cases hm : (x,y)∈cells
      · exact hm
      · simp [t,hm] at h
    have := moves ht ha
    omega

def initial_hits (s : State) (n : Nat) : List Point :=
  (((List.range (n-1)).map (fun i => (run s i).pos)).filter s.board).eraseDups

theorem initial_hits_bound
    (hb : ∀ i, i<n → X≤(run s i).pos.1 ∧ (run s i).pos.1≤X+3) :
    n ≤ 30*(initial_hits s n).length+26 := by
  apply initial_black_budget hb
  intro i hi h
  unfold initial_hits
  rw [List.mem_eraseDups,List.mem_filter]
  exact ⟨List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩,h⟩

theorem escape_black (s : State) (X : Int)
    (hc : ∀ p : Point, X≤p.1 → p.1≤X+3 → s.board p=true → p∈cells) :
    ∃ i, i≤30*cells.length+26 ∧ ((run s i).pos.1<X ∨ X+3<(run s i).pos.1) := by
  let N := 30*cells.length+26
  by_cases hb : ∀ i, i<N+1 → X≤(run s i).pos.1 ∧ (run s i).pos.1≤X+3
  · have ht := initial_black_budget (cells:=cells) hb (fun i hi => hc _
      (hb i (by omega)).1 (hb i (by omega)).2)
    unfold N at ht
    omega
  obtain ⟨i,hi⟩ := Classical.not_forall.mp hb
  unfold N at hi
  exact ⟨i,by omega,by omega⟩

theorem escape_white (s : State) (X : Int)
    (hc : ∀ p : Point, X≤p.1 → p.1≤X+3 → s.board p=false) :
    ∃ i, i≤26 ∧ ((run s i).pos.1<X ∨ X+3<(run s i).pos.1) := by
  apply escape_black (cells:=[]) s X
  intro p h₀ h₁ he
  rw [hc p h₀ h₁] at he
  contradiction

theorem white_sharp :
    ∃ s : State, (∀ p, s.board p=false) ∧
      ∀ i, i<26 → 0≤(run s i).pos.1 ∧ (run s i).pos.1≤3 := by
  let s : State := ⟨fun _ => false,(1,3),.west⟩
  have h : ∀ i : Fin 26, 0≤(run s i).pos.1 ∧ (run s i).pos.1≤3 := by
    unfold s
    decide +kernel
  exact ⟨s,fun _ => rfl,fun i hi => h ⟨i,hi⟩⟩

end LangtonsAnt.StripFour
