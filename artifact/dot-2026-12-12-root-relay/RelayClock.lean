import CriticalUniform

/-!
# Counting directed transitions between consecutive patch hits

A transition is charged at the source query. The target must be
strictly later, within the same window. In between, not a single
query may belong to the whole patch.
-/

namespace LangtonsAnt.RangePower.Root.Adaptive.Relay
open Phase (inside)
noncomputable section
open scoped Classical

structure Part (A P Q : List Point) : Prop where
  cover : ∀ z, z∈A ↔ z∈P ∨ z∈Q
  disjoint : ∀ z∈P, z∉Q

def Arrow (A P Q : List Point) (s : State) (i j : Nat) : Prop :=
  i<j ∧ (run s i).pos∈P ∧ (run s j).pos∈Q ∧
    ∀ k, i<k → k<j → (run s k).pos∉A

def Fast (A P Q : List Point) (d : Nat) (s : State) (n i : Nat) :=
  ∃ j<n, j≤i+d ∧ Arrow A P Q s i j

def freq (A P Q : List Point) (d : Nat) (s : State) (n : Nat) :=
  ((List.range n).filter (fun i => decide (Fast A P Q d s n i))).length

variable {A P Q : List Point} {s : State} {i j n d T : Nat}

theorem Part.symm (h : Part A P Q) : Part A Q P :=
  ⟨fun z => by rw [h.cover,or_comm],fun z hq hp => h.disjoint z hp hq⟩

theorem arrow_shift :
    Arrow A P Q s (T+i) (T+j) ↔ Arrow A P Q (run s T) i j := by
  unfold Arrow
  rw [run_add,run_add]
  constructor
  · rintro ⟨he,hp,hq,hw⟩
    refine ⟨by omega,hp,hq,?_⟩
    intro k hk hu
    rw [←run_add]
    exact hw _ (by omega) (by omega)
  · rintro ⟨he,hp,hq,hw⟩
    refine ⟨by omega,hp,hq,?_⟩
    intro k hk hu
    have := hw (k-T) (by omega) (by omega)
    rwa [←run_add,Nat.add_sub_of_le (by omega : T≤k)] at this

theorem fast_shift :
    Fast A P Q d s (T+n) (T+i) ↔ Fast A P Q d (run s T) n i := by
  constructor
  · rintro ⟨j,hj,ht,ha⟩
    have := ha.1
    refine ⟨j-T,by omega,by omega,arrow_shift.mp ?_⟩
    rwa [Nat.add_sub_of_le (by omega : T≤j)]
  · rintro ⟨j,hj,ht,ha⟩
    exact ⟨T+j,by omega,by omega,arrow_shift.mpr ha⟩

theorem freq_cut (A P Q : List Point) (d : Nat) (s : State) (T n : Nat) :
    freq A P Q d s (T+n) =
      ((List.range T).filter (fun i => decide (Fast A P Q d s (T+n) i))).length +
      freq A P Q d (run s T) n := by
  rw [freq,List.range_add,List.filter_append,List.length_append,List.filter_map,List.length_map]
  apply congrArg (Nat.add _)
  apply congrArg List.length
  apply List.filter_congr
  intro i _
  simp only [Function.comp_apply,fast_shift]

theorem freq_tail (A P Q : List Point) (d : Nat) (s : State) (T n : Nat) :
    freq A P Q d (run s T) n ≤ freq A P Q d s (T+n) := by
  rw [freq_cut]
  exact Nat.le_add_left _ _

theorem Arrow.pay (h : Arrow A P Q s i j) (hd : j≤i+d) (hn : 0<n) :
    freq A P Q d (run s j) n + 1 ≤ freq A P Q d s (j+n) := by
  rw [freq_cut]
  have he : i∈(List.range j).filter (fun u => decide (Fast A P Q d s (j+n) u)) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr h.1,decide_eq_true ⟨j,by omega,hd,h⟩⟩
  have := List.length_pos_of_mem he
  omega

theorem freq_pos (h : 0<freq A P Q d s n) :
    ∃ i j, j<n ∧ j≤i+d ∧ Arrow A P Q s i j := by
  obtain ⟨i,hi⟩ := List.length_pos_iff_exists_mem.mp h
  obtain ⟨j,hj,ht,hw⟩ := of_decide_eq_true (List.mem_filter.mp hi).2
  exact ⟨i,j,hj,ht,hw⟩

end
end LangtonsAnt.RangePower.Root.Adaptive.Relay
