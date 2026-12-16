import SignGridCard

/-!
# Unordered mergers and the exact start of metric periodicity

The roster records only the ordering i<j. Starting after every first
endpoint is both sufficient and necessary for two-sided preservation.
This is a characterization via an existential finite list, not an
algorithm to decide whether a last merger has already been seen.
-/

namespace LangtonsAnt.SignTrace.Grid

def Roster (s : State) (T P : Nat) (L : List (Nat × Nat)) :=
  ∀ i j, (i,j)∈L ↔ i<j ∧ Defect s T P i j

def start (T : Nat) : List (Nat × Nat) → Nat
  | [] => T
  | x::L => max (x.1+1) (start T L)

variable {s : State} {T P d V i j : Nat} {L : List (Nat × Nat)}

theorem mergers (hf : Forward s T P) (hp : 0<P) (hd : d∣P) (h4 : d∣4) :
    ∃ J : List (Nat × Nat), J.Nodup ∧ 2*J.length≤P*(P/d-1) ∧ Roster s T P J := by
  obtain ⟨I,hn,hl,he⟩ := defects hf hp hd h4
  let J := I.filter (fun x => decide (x.1<x.2))
  have hr : Roster s T P J := by
    intro i j
    simp only [J,List.mem_filter,he,decide_eq_true_eq,and_comm]
  have hu : J.Nodup := hn.filter _
  have hm : (J++J.map Prod.swap).Nodup := by
    refine List.nodup_append.mpr ⟨hu,List.pairwise_map.mpr ?_,?_⟩
    · apply hu.imp
      intro a b h he
      change a.swap=b.swap at he
      exact h (by simpa using congrArg Prod.swap he)
    rintro ⟨i,j⟩ hh _ hx
    obtain ⟨⟨k,l⟩,hy,rfl⟩ := List.mem_map.mp hx
    have hi := ((hr _ _).mp hh).1
    have hj := ((hr _ _).mp hy).1
    intro eq
    cases eq
    omega
  have hh : J++J.map Prod.swap ⊆ I := by
    intro x hx
    rcases List.mem_append.mp hx with ha|hb
    · exact (List.mem_filter.mp ha).1
    obtain ⟨⟨i,j⟩,hy,rfl⟩ := List.mem_map.mp hb
    exact (he j i).mpr ((hr i j).mp hy).2.reverse
  have hw := hm.length_le_of_subset hh
  rw [List.length_append,List.length_map] at hw
  exact ⟨J,hu,by omega,hr⟩

theorem cutoff : start T L≤V ↔ T≤V ∧ ∀ x∈L, x.1<V := by
  induction L with
  | nil => simp [start]
  | cons x L ih =>
    rw [start,Nat.max_le,ih,List.forall_mem_cons, Nat.succ_le_iff, and_left_comm]

theorem backward (hr : Roster s T P L) (ht : start T L≤V)
    (hi : V≤i) (hj : V≤j) (he : (run s (i+P)).pos=(run s (j+P)).pos) :
    (run s i).pos=(run s j).pos := by
  obtain ⟨hb,hh⟩ := cutoff.mp ht
  apply Classical.byContradiction
  intro hn
  have h : Defect s T P i j := ⟨by omega,by omega,hn,he⟩
  by_cases hl : i<j
  · have : i<V := hh _ ((hr i j).mpr ⟨hl,h⟩)
    omega
  have hl' : j<i := Nat.lt_of_le_of_ne (by omega) (fun h => hn (by rw [h]))
  have : j<V := hh _ ((hr j i).mpr ⟨hl',h.reverse⟩)
  omega

theorem stable (hf : Forward s T P) (hr : Roster s T P L) (hv : T≤V) :
    Equal s s V (V+P) ↔ start T L≤V := by
  rw [partition]
  constructor
  · intro h
    apply cutoff.mpr
    refine ⟨hv,?_⟩
    rintro ⟨i,j⟩ hm
    obtain ⟨hi,hj⟩ := (hr i j).mp hm
    change i<V
    apply Nat.lt_of_not_le
    intro he
    apply hj.before
    have hh := h (i-V) (j-V)
    rw [show V+(i-V)=i by omega,show V+(j-V)=j by omega,
      show V+P+(i-V)=i+P by omega,show V+P+(j-V)=j+P by omega] at hh
    exact hh.mpr hj.after
  intro ht i j
  rw [show V+P+i=V+i+P by omega,show V+P+j=V+j+P by omega]
  exact ⟨hf _ _ (by omega) (by omega),backward hr ht (by omega) (by omega)⟩

end LangtonsAnt.SignTrace.Grid
