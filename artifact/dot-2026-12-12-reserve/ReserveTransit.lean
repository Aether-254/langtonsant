import ReserveGlobal

/-!
# Translating trajectories leave infinitely many sites untouched

The full omission statement is conditional. It does hold for any
positive-period translating trajectory; the blank tape therefore
ascends to every exact count.
-/
namespace LangtonsAnt.Pigment.Reserve
open Strata Ledger
set_option maxHeartbeats 0
variable {s : State} {C d P T : Nat} {v : Point} {x : Stream}

theorem box (xs : List Point) :
    ∃ z : Int, 0<z ∧ ∀ p∈xs, -z<p.1 ∧ p.1<z := by
  induction xs with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons x xs ih =>
    obtain ⟨z,a,b⟩ := ih
    refine ⟨z+x.1.natAbs,by omega,?_⟩
    intro p m
    rcases List.mem_cons.mp m with rfl|m
    · omega
    have := b p m
    omega

theorem half (a : HighwayFrom s T P v) (u : 0<P) :
    ∃ z : Int, ∀ i,
      (0≤v.1 → -z<(run s i).pos.1) ∧ (v.1≤0 → (run s i).pos.1<z) := by
  obtain ⟨z,_,b⟩ := box ((List.range (T+P)).map fun i => (run s i).pos)
  refine ⟨z,?_⟩
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i<T+P
    · have e := b _ (List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩)
      exact ⟨fun _ => e.1,fun _ => e.2⟩
    have e := ih (i-P) (by omega)
    have r := (a (i-P) (by omega)).1
    rw [Nat.sub_add_cancel (by omega : P≤i)] at r
    rw [r]
    constructor
    · intro y
      have := e.1 y
      dsimp;omega
    intro y
    have := e.2 y
    dsimp;omega

theorem translated (a : HighwayFrom s T P v) (u : 0<P) : Infinite s := by
  intro xs
  obtain ⟨z,b⟩ := half a u
  obtain ⟨q,_,g⟩ := box xs
  by_cases j : 0≤v.1
  · refine ⟨(-max z q,0),?_,?_⟩
    · intro h
      have := (g _ h).1
      dsimp at this
      omega
    intro i e
    have h := (b i).1 j
    rw [e] at h
    dsimp at h
    omega
  refine ⟨(max z q,0),?_,?_⟩
  · intro h
    have := (g _ h).2
    dsimp at this
    omega
  intro i e
  have h := (b i).2 (by omega)
  rw [e] at h
  dsimp at h
  omega

theorem standard_exact (a : Standard x) (m : Cap C x) : Exact C x := by
  obtain ⟨d,l,h⟩ := cheapest m
  obtain ⟨f,_,rfl⟩ := m
  obtain ⟨_,_,_,v⟩ := standard_trace.mp a
  exact (above (s:=f.toState) h).mpr (translated v.1 (by decide)) C l

theorem blank_exact (C : Nat) : Exact C (readColor blank) :=
  standard_exact ⟨12080,blank_standard.2⟩ (increase (Nat.zero_le _) (singleton.mpr rfl))

theorem one : Closed (Exact 1) := by
  apply (filled 1).mpr
  intro x a
  obtain ⟨d,l,h⟩ := cheapest a
  by_cases u : d=0
  · subst d
    rw [singleton.mp h.1]
    exact blank_exact 1
  have e : d=1 := by omega
  obtain ⟨f,b,v,r,z,_⟩ := min_present h
  exact ⟨f,b,v,r.trans e,z⟩

theorem consequence (h : HighwayConjecture) : ∀ C, Closed (Exact C) :=
  fun C => (filled C).mpr (fun _ a => standard_exact (direct h a) a)

#print axioms half
#print axioms translated
#print axioms standard_exact
#print axioms blank_exact
#print axioms one
#print axioms consequence
end LangtonsAnt.Pigment.Reserve
