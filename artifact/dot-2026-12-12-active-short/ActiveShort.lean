import ActiveCadence
import ActiveShortTable
import SingleBlackEarly.C0001
import SingleBlackEarly.C0002
import SingleBlackEarly.C0003
import SingleBlackEarly.C0004
import SingleBlackEarly.C0005
import SingleBlackEarly.C0006
import SingleBlackEarly.C0007
import SingleBlackEarly.C0008
import SingleBlackEarly.C0009
import SingleBlackEarly.C0010
import SingleBlackEarly.C0011
import SingleBlackEarly.C0012
import SingleBlackEarly.C0013
import SingleBlackEarly.C0014
import SingleBlackEarly.C0015
import SingleBlackEarly.C0016
import SingleBlackEarly.C0017
import SingleBlackEarly.C0018
import SingleBlackEarly.C0019
import SingleBlackEarly.C0020
import SingleBlackEarly.C0021
import SingleBlackEarly.C0022
import SingleBlackEarly.C0023
import SingleBlackEarly.C0024
import SingleBlackEarly.C0025
import SingleBlackEarly.C0026
import SingleBlackEarly.C0027
import SingleBlackEarly.C0028
import SingleBlackEarly.C0029
import SingleBlackEarly.C0030
import SingleBlackEarly.C0031
import SingleBlackEarly.C0032
import SingleBlackEarly.C0033
import SingleBlackEarly.C0034

namespace LangtonsAnt.Bilateral.Active.Short
open Cadence Roster Surplus Compact Focus

theorem records (r : FiniteState) (n i : Nat) (hi : i<n) :
    row (table r n) i=((run r.toState i).pos,readColor r.toState i) := by
  induction n generalizing i r with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have hh := ih r.step i (by omega)
      have he : run r.step.toState i=run r.toState (i+1) := by
        rw [FiniteState.toState_step,Nat.add_comm i 1,run_add r.toState 1] <;> rfl
      unfold readColor at hh ⊢
      rw [he] at hh
      rw [row,table,List.getD_cons_succ]
      exact hh

theorem blank_row {T i : Nat} (hi : i<2*T) :
    row (trace T) i=((run blank i).pos,readColor blank i) := by
  simpa only [trace,finiteBlank_toState] using records finiteBlank _ _ hi

theorem sound {cells : List Point} {T : Nat} (hp : 0<T)
    (h : test cells T=true)
    (hc : ∀ q ∈ cells, EventuallyStandard (singleBlack q)) : Test T := by
  change ((List.range T).all (fun i => decide ((row (trace T) i).1 ∈ (0,0)::cells)) &&
    (List.range T).all (fun d => (List.range T).any (mark (trace T) (d+1))))=true at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hl,hm⟩ := h
  refine ⟨hp,?_,?_⟩
  · intro i hi hj hf
    have he := List.all_eq_true.mp hl i (List.mem_range.mpr hj)
    have hh : (row (trace T) i).1 ∈ (0,0)::cells := of_decide_eq_true he
    rw [blank_row (by omega : i<2*T)] at hh
    rcases List.mem_cons.mp hh with hr|hr
    · exact False.elim (hf 0 hi hr.symm)
    · exact hc _ hr
  · intro d hd hu
    have he := List.all_eq_true.mp hm (d-1) (List.mem_range.mpr (by omega))
    obtain ⟨j,hj,he'⟩ := List.any_eq_true.mp he
    have hl' := List.mem_range.mp hj
    have hn : (row (trace T) j).2≠(row (trace T) (d-1+1+j)).2 :=
      of_decide_eq_true he'
    rw [show d-1+1=d by omega,blank_row (by omega : j<2*T),
      blank_row (by omega : d+j<2*T)] at hn
    exact ⟨j,hl',hn⟩

theorem checked_cells : ∀ q ∈ cells, EventuallyStandard (singleBlack q) := by
  intro q hq
  simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkSingleBlackFast_sound sbCell0001
  · exact checkSingleBlackFast_sound sbCell0002
  · exact checkSingleBlackFast_sound sbCell0003
  · exact checkSingleBlackFast2_sound sbCell0004
  · exact checkSingleBlackFast_sound sbCell0005
  · exact checkSingleBlackFast_sound sbCell0006
  · exact checkSingleBlackFast_sound sbCell0007
  · exact checkSingleBlackFast_sound sbCell0008
  · exact checkSingleBlackFast_sound sbCell0009
  · exact checkSingleBlackFast_sound sbCell0010
  · exact checkSingleBlackFast_sound sbCell0011
  · exact checkSingleBlackFast2_sound sbCell0012
  · exact checkSingleBlackFast_sound sbCell0013
  · exact checkSingleBlackFast_sound sbCell0014
  · exact checkSingleBlackFast_sound sbCell0015
  · exact checkSingleBlackFast_sound sbCell0016
  · exact checkSingleBlackFast_sound sbCell0017
  · exact checkSingleBlack_sound sbCell0018
  · exact checkSingleBlackFast_sound sbCell0019
  · exact checkSingleBlackFast_sound sbCell0020
  · exact checkSingleBlackFast_sound sbCell0021
  · exact checkSingleBlackFast_sound sbCell0022
  · exact checkSingleBlackFast_sound sbCell0023
  · exact checkSingleBlackFast_sound sbCell0024
  · exact checkSingleBlackFast_sound sbCell0025
  · exact checkSingleBlackFast_sound sbCell0026
  · exact checkSingleBlackFast_sound sbCell0027
  · exact checkSingleBlackFast_sound sbCell0028
  · exact checkSingleBlackFast_sound sbCell0029
  · exact checkSingleBlackFast_sound sbCell0030
  · exact checkSingleBlackFast_sound sbCell0031
  · exact checkSingleBlackFast_sound sbCell0032
  · exact checkSingleBlackFast_sound sbCell0033
  · exact checkSingleBlackFast_sound sbCell0034

theorem certified : Test 85 := sound (by decide) checked checked_cells

theorem lower {p v : Point} {P t : Nat} (h : Singleton.Screen p P v t) : 85≤t :=
  enough certified.cleared h

theorem gap {s : State} {t i j : Nat} (h : Translates s t) (hi : t≤i) (hj : i<j)
    (ha : low s 1 i) (hb : low s 1 j) : i+86≤j :=
  spacing certified h hi hj ha hb

theorem thin (s : State) : Thin (low s 1) 86 := one certified s

theorem bound {s : State} (h : ¬Moves s) : Upper (low s 2) 86 := two h certified

end LangtonsAnt.Bilateral.Active.Short
