import BlankClock
import OnsetCases

/-! The blank ant realizes the exceptional phase offset 23 in the
attainable-pair classification. All positive periods are allowed in
the physical minimum; the canonical minimum uses the literal word. -/
namespace LangtonsAnt.Oblique.Clock

theorem Fundamental.onset {s : State} {t P : Nat} {v : Point}
    (h : Fundamental s t P v) : Onset.Physical s t :=
  ⟨⟨P,v,h.pos,h.shift⟩,fun i Q hq w g => h.entry i Q w hq g⟩

theorem blank_physical_onset : Onset.Physical blank 9977 := first_clock.onset

theorem blank_canonical_onset : Onset.Canonical blank 10000 := by
  refine ⟨⟨(-2,-2),first_standard⟩,?_⟩
  intro t v hv
  obtain ⟨_,k,hk⟩ := blank_standard_iff.mp hv
  omega

theorem blank_pair : Onset.Attained 9977 10000 := by
  refine ⟨blank,?_,blank_physical_onset,blank_canonical_onset⟩
  exact ⟨[],by simp [blank]⟩

theorem blank_permitted : Onset.Permitted 9977 10000 :=
  Onset.attainable_iff 9977 10000 |>.mp blank_pair

theorem blank_last : Onset.Last Onset.guide 80 :=
  blank_permitted.2.2.resolve_left (by decide)

#print axioms blank_last
#print axioms Fundamental.onset
#print axioms blank_physical_onset
#print axioms blank_canonical_onset
#print axioms blank_pair
#print axioms blank_permitted
end LangtonsAnt.Oblique.Clock

/-!
# Earliest positional and canonical times

An incoming heading can be omitted for one, and only one,
observation. This shifts the positive delay spectrum by one;
time zero must combine the physical starts 0 and 1.
-/
namespace LangtonsAnt.Oblique.Clock

def FirstPosition (s : State) (t : Nat) : Prop :=
  (∃ Q v, 0<Q ∧ Spatial s t Q v) ∧ ∀ j Q v, 0<Q → Spatial s j Q v → t≤j

def Pair (t U : Nat) : Prop :=
  ∃ s : State, FiniteSupport s.board ∧ FirstPosition s t ∧ Onset.Canonical s U

variable {s : State} {T U t : Nat} {v w : Point}

theorem positional (h : Onset.Physical s T) : FirstPosition s (T-1) := by
  obtain ⟨⟨Q,u,hq,hu⟩,he⟩ := h
  refine ⟨⟨Q,u,hq,spatial_iff.mpr (fun i hi => hu i (by omega))⟩,?_⟩
  intro j P w hp hw
  have := he (j+1) P hp w hw.pose
  omega

theorem blank_position_pair : Pair 9976 10000 :=
  ⟨blank,⟨[],by simp [blank]⟩,positional blank_physical_onset,blank_canonical_onset⟩

theorem pair_iff : Pair t U ↔ ∃ T, T-1=t ∧ Onset.Attained T U := by
  constructor
  · rintro ⟨s,hf,hp,hc⟩
    obtain ⟨v,hv⟩ := hc.1
    obtain ⟨T,_,ht,_,_⟩ := Onset.minima hv
    have hg := positional ht
    obtain ⟨Q,u,hq,hu⟩ := hp.1
    obtain ⟨P,w,hp',hw⟩ := hg.1
    exact ⟨T,Nat.le_antisymm (hg.2 t Q u hq hu) (hp.2 _ P w hp' hw),s,hf,ht,hc⟩
  · rintro ⟨T,rfl,s,hf,hp,hc⟩
    exact ⟨s,hf,positional hp,hc⟩

theorem position_spectrum (t U : Nat) :
    Pair t U ↔ (t=0 ∧ U≤104) ∨
      (0<t ∧ ∃ g ∈ Onset.delays, U=t+1+g) := by
  rw [pair_iff]
  constructor
  · rintro ⟨T,ht,h⟩
    obtain ⟨hl,hu,hg⟩ := (Onset.classification T U).mp h
    by_cases he : t=0
    · exact .inl ⟨he,by omega⟩
    · exact .inr ⟨by omega,U-T,hg.resolve_left (by omega),by omega⟩
  · rintro (⟨rfl,hu⟩|⟨ht,g,hg,rfl⟩)
    · by_cases he : U=104
      · subst U
        exact ⟨1,rfl,(Onset.sharp 1 (by decide)).2⟩
      · exact ⟨0,rfl,(Onset.classification 0 U).mpr (by omega)⟩
    · exact ⟨t+1,by omega,(Onset.gap_iff (t+1) g (by omega)).mpr hg⟩

theorem position_rewind (d : Nat) :
    (∀ (s : State) (U : Nat) (v : Point), FiniteSupport s.board →
      StandardHighwayFrom s U v → Spatial s (U-d) 104 v) ↔ d≤3 := by
  constructor
  · intro h
    obtain ⟨s,hf,hp,hc⟩ := (Onset.sharp 2 (by decide)).1
    obtain ⟨v,hv⟩ := hc.1
    have := hp.2 _ 104 (by decide) v (h s _ v hf hv).pose
    omega
  · intro hd s U v _ hh
    apply spatial_iff.mpr
    exact fun i hi => Onset.rewind_two hh i (by omega)

theorem blank_rewind (d : Nat) :
    HighwayFrom blank (10000-d) 104 (-2,-2) ↔ d≤23 := by
  constructor
  · intro h
    have := first_clock.entry _ _ _ (by decide : 0<104) h
    omega
  · exact fun hd i hi => first_clock.shift i (by omega)

theorem blank_rewind_position (d : Nat) :
    Spatial blank (10000-d) 104 (-2,-2) ↔ d≤24 := by
  rw [spatial_iff]
  constructor
  · intro h
    have := first_clock.entry _ _ _ (by decide : 0<104) h
    omega
  · exact fun hd i hi => first_clock.shift i (by omega)

theorem fundamental_standard (h : Onset.Physical s t) (hc : StandardHighwayFrom s U v) :
    Fundamental s t 104 v := by
  refine ⟨by decide,Onset.canonical_here h hc,?_,?_⟩
  · exact fun i Q w hq hw => h.2 i Q hq w hw
  · intro i Q w hq hw
    apply Nat.le_of_not_lt
    intro hl
    apply blank_minimal_read_period Q hq hl
    intro j
    have he := (pull hc.1 (by decide) hw).reads_periodic (n:=U+j) (by omega)
    rw [Nat.add_assoc,hc.2,hc.2] at he
    rw [Nat.add_assoc,blank_standard.2,blank_standard.2,he]

theorem standard_starts (h : Onset.Canonical s U) (hc : StandardHighwayFrom s U v) :
    StandardHighwayFrom s T w ↔ w=v ∧ ∃ k, T=U+104*k := by
  obtain ⟨t,_,ht,_,_⟩ := Onset.minima hc
  have hf := fundamental_standard ht hc
  have hu := hf.entry U 104 v (by decide) hc.1
  constructor
  · intro g
    have hs : Synced s T U := fun j => (g.2 j).trans (hc.2 j).symm
    have he := hf.synced_iff.mp hs
    have := h.2 T w g
    exact ⟨unique g.1 hc.1,(T-U)/104,by omega⟩
  · rintro ⟨rfl,k,rfl⟩
    have hs : Synced s (U+104*k) U := hf.synced_iff.mpr (by omega)
    exact ⟨fun j hj => hc.1 j (by omega),fun j => (hs j).trans (hc.2 j)⟩

#print axioms positional
#print axioms blank_position_pair
#print axioms pair_iff
#print axioms position_spectrum
#print axioms position_rewind
#print axioms blank_rewind
#print axioms blank_rewind_position
#print axioms fundamental_standard
#print axioms standard_starts
end LangtonsAnt.Oblique.Clock
