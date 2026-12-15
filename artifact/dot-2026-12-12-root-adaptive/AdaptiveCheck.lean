import AdaptiveNormalize

/-!
# Decision at a prescribed affine intercept

For b>0 the Boolean test is equivalent to validity at all horizons.
A negative answer has a normalized witness with both its finite ink
and its chosen patch contained in the actual query list. The horizon
is an explicit upper bound, not a claim of computational feasibility.
-/

namespace LangtonsAnt.RangePower.Root.Adaptive
open Phase (inside)

variable {m a b K N : Nat}

def check (m a b K : Nat) := !bad m a b K (horizon m a b K)

theorem check_iff (hb : 0<b) :
    check m a b K=true ↔ Valid m a b K := by
  rw [←short_iff hb,check,Bool.not_eq_true',←Bool.not_eq_true,bad_iff]
  simp only [Short,not_exists,not_and,Nat.not_lt]

def validDec (m a b K : Nat) (hb : 0<b) : Decidable (Valid m a b K) :=
  decidable_of_iff (check m a b K=true) (check_iff hb)

theorem uniform_iff (hb : 0<b) :
    Uniform m a b ↔ ∃ K, check m a b K=true := by
  rw [affine_iff hb]
  simp only [check_iff hb]

theorem replay {s t : State} {n : Nat}
    (hm : Match s t (probes s n)) (A : List Point) :
    inside A s n = inside (A.filter (fun p => decide (p∈probes t n))) t n := by
  have hu := StripFour.replay_on_queries (n:=n) hm.1 hm.2.1 (by
    intro i hi
    exact hm.2.2 _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))
  unfold inside Mouth.tally Mouth.times
  apply congrArg List.length
  apply List.filter_congr
  intro i hi
  have hp : (run t i).pos∈probes t n := List.mem_map.mpr ⟨i,hi,rfl⟩
  rw [hu i (Nat.le_of_lt (List.mem_range.mp hi))]
  simp [hp]

theorem witness_iff :
    check m a b K=false ↔
      ∃ s, Canonical s ∧ FiniteSupport s.board ∧ ∃ n≤horizon m a b K,
        (∀ z, s.board z=true → z∈probes s n) ∧
        ∃ A, A.length≤m ∧ A⊆probes s n ∧ b*n+K<a*inside A s n := by
  rw [check,Bool.not_eq_false',bad_iff]
  constructor
  · rintro ⟨s,A,ha,n,hn,hv⟩
    let u := normalize s.dir s.pos s
    have hs : Canonical u := normalized _ _ rfl
    obtain ⟨t,he,hf,hw⟩ := realize u n
    refine ⟨t,⟨he.1.symm.trans hs.1,he.2.1.symm.trans hs.2⟩,hf,n,hn,hw,
      (A.map (relocate s)).filter (fun p => decide (p∈probes t n)),?_,?_,?_⟩
    · exact Nat.le_trans (List.length_filter_le _ _) (by rwa [List.length_map])
    · intro p hp
      exact of_decide_eq_true (List.mem_filter.mp hp).2
    · rw [←replay he]
      rwa [show u=normalize s.dir s.pos s by rfl,relocate_inside]
  · rintro ⟨s,_,_,n,hn,_,A,ha,_,hv⟩
    exact ⟨s,A,ha,n,hn,hv⟩

theorem finite_iff (hb : 0<b) :
    Valid m a b K ↔ ∀ s, Canonical s → FiniteSupport s.board →
      ∀ A, A.length≤m → ∀ n, a*inside A s n ≤ b*n+K := by
  constructor
  · exact fun h s _ _ => h s
  · intro h
    rw [←check_iff hb,←Bool.not_eq_false,witness_iff]
    rintro ⟨s,hs,hf,n,_,_,A,ha,_,hv⟩
    exact Nat.not_lt_of_ge (h s hs hf A ha n) hv

end LangtonsAnt.RangePower.Root.Adaptive
