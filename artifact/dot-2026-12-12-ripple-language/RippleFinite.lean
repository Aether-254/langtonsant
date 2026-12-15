import RippleComplement

/-!
# Infinite identification does not imply a finite stopping test

At every actual signal and every horizon N, some ant on a finite
board produces the same first N+1 observations with the other key.
The counterfeit may depend on N: this is not one infinite ambiguous
signal on two finite boards.
-/
namespace LangtonsAnt.Ripple

def visits (s : State) (N : Nat) := (List.range N).map fun i => (run s i).pos

def restrict (s : State) (N : Nat) : State :=
  {s with board := fun p => if p ∈ visits s N then s.board p else false}

theorem restrict_finite (s : State) (N : Nat) :
    ∀ p, (restrict s N).board p=true → p∈visits s N := by
  intro p h
  by_cases hp : p∈visits s N
  · exact hp
  · simp [restrict,hp] at h

theorem restrict_prefix (s : State) {N n : Nat} (h : n≤N) :
    (run (restrict s N) n).pos=(run s n).pos ∧
    (run (restrict s N) n).dir=(run s n).dir ∧
    ∀ p, p∈visits s N → (run (restrict s N) n).board p=(run s n).board p := by
  induction n with
  | zero => exact ⟨rfl,rfl,fun p hp => ite_eq_left hp⟩
  | succ n ih =>
    obtain ⟨hp,hd,hb⟩ := ih (by omega)
    have hc := hb _ (List.mem_map.mpr ⟨n,List.mem_range.mpr h,rfl⟩)
    simp only [run_succ,step,hp,hd,hc,true_and]
    intro p hx
    by_cases he : p=(run s n).pos
    · subst p; simp only [flip_same,hc]
    · rw [flip_other _ he, flip_other _ he, hb _ hx]

theorem restrict_read (s : State) {N n : Nat} (h : n<N) :
    readColor (restrict s N) n=readColor s n := by
  obtain ⟨hp,_,hb⟩ := restrict_prefix s (Nat.le_of_lt h)
  unfold readColor
  rw [hp,hb _ (List.mem_map.mpr ⟨n,List.mem_range.mpr h,rfl⟩)]

/-- The second board uses no more than N initially black sites. -/
theorem counterfeit (s : State) (N : Nat) :
    ∃ b : State, (∃ L : List Point, L.length=N ∧ ∀ p, b.board p=true → p∈L) ∧
      key b= !(key s) ∧ (∀ i, i≤N → signal b i=signal s i) ∧
      ∀ i, i<N → readColor b i= !(readColor s i) := by
  refine ⟨restrict (negative s) N,⟨_,by simp [visits],restrict_finite _ _⟩,negative_key s,?_,?_⟩
  · intro i hi
    exact (congrArg mark (restrict_prefix (negative s) hi).1).trans (negative_signal s i)
  · intro i hi
    rw [restrict_read _ hi,negative_read]

/-- Every key oracle exact on all finite boards is discontinuous,
    even relative to the set of signals from those boards. -/
theorem no_neighborhood (oracle : (Nat → Bool) → Bool)
    (correct : ∀ s : State, FiniteSupport s.board → oracle (signal s)=key s)
    {s : State} (hs : FiniteSupport s.board) (N : Nat) :
    ∃ b : State, FiniteSupport b.board ∧ (∀ i, i≤N → signal b i=signal s i) ∧
      oracle (signal b)≠oracle (signal s) := by
  obtain ⟨b,⟨L,_,hL⟩,hk,he,_⟩ := counterfeit s N
  have hb : FiniteSupport b.board := ⟨L,hL⟩
  refine ⟨b,hb,he,?_⟩
  rw [correct s hs,correct b hb,hk]
  simp

end LangtonsAnt.Ripple
