import OnsetTable

/-!
# Consequences of the exact onset spectrum

Even if a given canonical certificate does not start at the least
canonical time, the same translation law holds at least two steps
earlier, truncated only by the origin of time. Two is optimal.
-/
namespace LangtonsAnt.Onset

theorem range_check : ∀ g ∈ delays, 2≤g ∧ g≤103 := by decide

theorem gap_iff (T g : Nat) (ht : 0<T) : Attained T (T+g) ↔ g ∈ delays := by
  rw [classification,show T+g-T=g by omega]
  constructor
  · rintro ⟨_,_,he⟩
    exact he.resolve_left (by omega)
  · intro h
    have := range_check _ h
    exact ⟨by omega,by omega,Or.inr h⟩

theorem any_gap {s : State} {T U : Nat} (hp : Physical s T) (hc : Canonical s U)
    (ht : 0<T) : U-T ∈ delays ∧ T+2≤U ∧ U≤T+103 := by
  have hh := permitted hp hc
  have hu := gap hp hc
  have hl := hh.2.2.resolve_left (by omega)
  have hx : T+103-U<104 := by omega
  have he := (last_iff hx).mp hl
  rw [show 103-(T+103-U)=U-T by omega] at he
  have := range_check _ he
  exact ⟨he,by omega,by omega⟩

theorem minima {s : State} {U : Nat} {v : Point} (h : StandardHighwayFrom s U v) :
    ∃ t u, Physical s t ∧ Canonical s u ∧ u≤U := by
  obtain ⟨t,hp,hp'⟩ := exists_first_nat (fun t => ∃ Q w, 0<Q ∧ HighwayFrom s t Q w)
    ⟨U,104,v,by decide,h.1⟩
  obtain ⟨u,hc,hc'⟩ := exists_first_nat (fun u => ∃ w, StandardHighwayFrom s u w) ⟨U,v,h⟩
  have hh : Physical s t := by
    refine ⟨hp,?_⟩
    intro j Q hq w hw
    exact Nat.le_of_not_gt (fun hj => hp' j hj ⟨Q,w,hq,hw⟩)
  have hg : Canonical s u := by
    refine ⟨hc,?_⟩
    intro j w hw
    exact Nat.le_of_not_gt (fun hj => hc' j hj ⟨w,hw⟩)
  exact ⟨t,u,hh,hg,hg.2 _ _ h⟩

theorem rewind_two {s : State} {U : Nat} {v : Point} (h : StandardHighwayFrom s U v) :
    HighwayFrom s (U-2) 104 v := by
  obtain ⟨t,u,hp,hc,hu⟩ := minima h
  have ht : t≤U-2 := by
    by_cases he : 0<t
    · have := (any_gap hp hc he).2.1
      omega
    · omega
  exact fun j hj => canonical_here hp h j (by omega)

theorem sharp (T : Nat) (ht : 0<T) : Attained T (T+2) ∧ Attained T (T+103) := by
  rw [gap_iff _ _ ht,gap_iff _ _ ht]
  decide

theorem universal_iff (d : Nat) :
    (∀ (s : State) (U : Nat) (v : Point), FiniteSupport s.board →
      StandardHighwayFrom s U v → HighwayFrom s (U-d) 104 v) ↔ d≤2 := by
  constructor
  · intro h
    obtain ⟨s,hf,hp,hc⟩ := (sharp 1 (by decide)).1
    obtain ⟨v,hh⟩ := hc.1
    have := hp.2 _ 104 (by decide) v (h s _ v hf hh)
    omega
  · intro hd s U v _ h j hj
    exact rewind_two h j (by omega)

end LangtonsAnt.Onset
