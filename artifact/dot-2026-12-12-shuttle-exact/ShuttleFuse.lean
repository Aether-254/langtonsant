import ShuttleGate

/-! # First canonical phase and its exact starting point -/
namespace LangtonsAnt.Shuttle

variable {s : State} {K : Nat} {Y : Int}

theorem Entry.read (h : Entry s K Y) (j : Nat) :
    readColor s (K+2+j) = readColor anchor (80+j) := by
  have hr := follows h.arrive j
  have he : readColor (run s (K+2)) j = readColor (gate Y) j := by
    unfold readColor
    rw [hr.1]
    exact hr.2.2 _ (gate_low Y j)
  rw [gate,translate_readColor] at he
  simpa only [readColor,← run_add] using he

theorem Entry.canonical (h : Entry s K Y) : StandardHighwayFrom s (K+26) (-2,-2) := by
  refine ⟨fun n hn => h.physical n (by omega),?_⟩
  intro j
  rw [show K+26+j=K+2+(24+j) by omega,h.read]
  change readColor highwaySeed.toState (80+(24+j)) = _
  rw [show 80+(24+j)=j+104 by omega,highwaySeed_exact_reads,standardColor_eq_certifiedColor]
  simp [certifiedColor]

theorem Entry.first_canonical (h : Entry s K Y) {T : Nat} {v : Point}
    (hp : StandardHighwayFrom s T v) : K+26 ≤ T := by
  apply Nat.le_of_not_gt
  intro ht
  have ha := h.earliest (by decide) hp.1
  let q := K+26-T
  have hq : 0<q := by unfold q;omega
  have hs : q<104 := by unfold q;omega
  apply highwaySeed_minimal_read_period q hq hs
  intro j
  rw [highwaySeed_exact_reads,highwaySeed_exact_reads,← standardColor_eq_certifiedColor,
    ← standardColor_eq_certifiedColor,← hp.2 (j+q),← h.canonical.2 j,
    show T+(j+q)=K+26+j by unfold q;omega]

theorem Entry.exact_onset (h : Entry s K Y) :
    HighwayFrom s (K+1) 104 (-2,-2) ∧
    (∀ T Q, 0<Q → ∀ v, HighwayFrom s T Q v → K+1 ≤ T) ∧
    StandardHighwayFrom s (K+26) (-2,-2) ∧
    (∀ T v, StandardHighwayFrom s T v → K+26 ≤ T) :=
  ⟨h.physical,fun _ _ hq _ hp => h.earliest hq hp,
    h.canonical,fun _ _ hp => h.first_canonical hp⟩

end LangtonsAnt.Shuttle
