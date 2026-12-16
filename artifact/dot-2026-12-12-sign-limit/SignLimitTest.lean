import SignLimitBranch

/-!
# A converse for arbitrary physical read limits

A failed fixed-gap comparison survives in a physical read limit at
offset zero. It is essential here to test every actual limit, not
just those with finite active supply.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit
open Bilateral Bilateral.Active Bilateral.Active.Focus Bilateral.Active.Compact

variable {s z : State} {P T N d n t a k : Nat} {S : Nat → Prop}

theorem failed (h : ¬Fixed s P d) :
    ∃ z, Cluster s z ∧ ¬(Hit z 0 d ↔ Hit z P d) := by
  let A := fun i => ¬(Hit s i d ↔ Hit s (i+P) d)
  have he : Frequent A := by
    intro B
    apply Classical.byContradiction
    intro hn
    exact h ⟨B,fun i hi => Classical.byContradiction fun he => hn ⟨i,hi,he⟩⟩
  obtain ⟨z,hz⟩ := extract s he
  refine ⟨z,hz.cluster,?_⟩
  intro hg
  obtain ⟨i,_,hi,hh⟩ := hz (P+d) 0
  have hx := observe hh (show 0+d≤P+d by omega)
  rw [Nat.add_zero] at hx
  exact hi (hx.trans (hg.trans (observe hh (Nat.le_refl _)).symm))

theorem test : Stable s P ↔
    ∀ z, Cluster s z → ∀ d, (Hit z 0 d ↔ Hit z P d) := by
  constructor
  · intro h z hz d
    simpa using triangular.mp (Along.transfer hz h) 0 d
  intro h
  apply finite.mpr
  intro d
  apply Classical.byContradiction
  intro he
  obtain ⟨z,hz,hn⟩ := failed he
  exact hn (h z hz d)

theorem all : Stable s P ↔ ∀ z, Cluster s z → Equal z z 0 (0+P) := by
  refine ⟨fun h _ hz => Along.transfer hz h,?_⟩
  intro h
  apply test.mpr
  intro z hz d
  simpa using triangular.mp (h z hz) 0 d

theorem row_only : Stable s P ↔
    ∀ z, Cluster s z → ∀ d, H z 0 d=H z P d := by
  constructor
  · intro h z hz d
    simpa using (all.mp h z hz) 0 d
  intro h
  apply all.mpr
  intro z hz i d
  have he := h _ (Along.shift hz i) d
  simp only [H,←run_add,Nat.add_zero] at he
  rw [Nat.zero_add,Nat.zero_add,Nat.add_comm P i]
  exact he

end LangtonsAnt.SignTrace.Grid.Local.Limit
