import SignGridCut

/-!
# From one-sided coincidence preservation to physical translation

The symmetry of the reset metric is recovered without hypotheses
on the initial ink. Passing from the metric to raw turns needs only
one finite contact deadline, in particular finite active ink suffices.
-/

namespace LangtonsAnt.SignTrace.Grid
open Delta (EndAt FiniteAt ActiveFinite)

variable {s : State} {T P A V D E : Nat}

theorem late (h : Forward s T P) (hp : 0<P) : ∃ V, T≤V ∧ Equal s s V (V+P) := by
  obtain ⟨L,_,_,hr⟩ := mergers h hp (Nat.one_dvd _) (Nat.one_dvd _)
  have ht : T≤start T L := (cutoff.mp (Nat.le_refl (start T L))).1
  exact ⟨_,ht,(stable h hr ht).mpr (Nat.le_refl _)⟩

theorem metric : (∃ T, Forward s T P) ↔ ∃ T, Equal s s T (T+P) := by
  constructor
  · rintro ⟨T,h⟩
    by_cases hp : 0<P
    · obtain ⟨V,_,he⟩ := late h hp
      exact ⟨V,he⟩
    rw [show P=0 by omega]
    exact ⟨T,fun _ _ => rfl⟩
  exact fun ⟨T,h⟩ => ⟨T,next h⟩

theorem translation_at (he : Equal s s V (V+P))
    (hd : EndAt s V D) (hh : EndAt s (V+P) E) :
    ∃ v, HighwayFrom s (max D (E-P)) P v := by
  apply Oblique.Clock.reads_iff.mp
  intro i hi
  have ha := hd.lo
  obtain ⟨j,rfl⟩ := Nat.le.dest (show V≤i by omega)
  rw [show V+j+P=V+P+j by omega]
  exact (raw_after (first he) hd hh j (by omega) (by omega)).symm

theorem one_deadline (h : Forward s T P) (hp : 0<P) (ha : FiniteAt s A) :
    ∃ U v, T≤U ∧ HighwayFrom s U P v := by
  obtain ⟨V,hv,he⟩ := late h hp
  have ht := leaves h hp
  have h₀ := (Delta.spread ht A).mpr ha
  obtain ⟨D,hd⟩ := (Delta.spread ht V).mp h₀
  obtain ⟨E,hh⟩ := (Delta.spread ht (V+P)).mp h₀
  obtain ⟨v,hv'⟩ := translation_at he hd hh
  have := hd.lo
  exact ⟨_,v,by omega,hv'⟩

theorem motion (hf : ActiveFinite s) (h : Forward s T P) :
    ∃ U v, T≤U ∧ HighwayFrom s U P v := by
  by_cases hp : 0<P
  · exact one_deadline h hp (Delta.all_iff.mpr ⟨leaves h hp,hf⟩ T)
  rw [show P=0 by omega]
  exact ⟨T,(0,0),Nat.le_refl _,by simp [HighwayFrom]⟩

theorem criterion (hf : ActiveFinite s) :
    (∃ T, Forward s T P) ↔ ∃ U v, HighwayFrom s U P v := by
  constructor
  · rintro ⟨T,h⟩
    obtain ⟨U,v,_,hv⟩ := motion hf h
    exact ⟨U,v,hv⟩
  exact fun ⟨U,_,h⟩ => ⟨U,next (physical h)⟩

theorem finite_board (hf : FiniteSupport s.board) (P : Nat) :
    (∃ T, Forward s T P) ↔ ∃ U v, HighwayFrom s U P v :=
  criterion (active hf)

theorem reset_period (hf : FiniteSupport s.board) (P : Nat) :
    (∃ T, Equal s s T (T+P)) ↔ ∃ U v, HighwayFrom s U P v :=
  metric.symm.trans (finite_board hf P)

/-- A one-way condition involving scalar Hamming values alone. -/
def Carries (s : State) (T P : Nat) : Prop :=
  ∀ a j, T≤a → down s a (j+1)≠down s (a+1) j →
    down s (a+P) (j+1)≠down s (a+P+1) j

theorem scalar : Carries s T P ↔ Forward s T P := by
  constructor
  · intro h
    have hh (i j : Nat) (hi : T≤i) (hl : i<j) (he : (run s j).pos=(run s i).pos) :
        (run s (j+P)).pos=(run s (i+P)).pos := by
      have hm : Hit s i (j-i-1+1) := by
        rw [Hit,Delta.Same,show i+(j-i-1+1)=j by omega,he]
      have hx := (adjacent _ _ _).mpr (h _ _ hi ((adjacent _ _ _).mp hm))
      rwa [Hit,Delta.Same,show i+P+(j-i-1+1)=j+P by omega] at hx
    intro i j hi hj he
    by_cases hl : i<j
    · exact (hh _ _ hi hl he.symm).symm
    by_cases hr : j<i
    · exact hh _ _ hj hr he
    rw [show i=j by omega]
  intro h a j ha he
  have hh := (adjacent _ _ _).mpr he
  apply (adjacent _ _ _).mp
  rw [Hit,Delta.Same,show a+P+(j+1)=a+(j+1)+P by omega]
  exact h _ _ (by omega) ha hh

theorem carries_iff (hf : FiniteSupport s.board) (P : Nat) :
    (∃ T, Carries s T P) ↔ ∃ U v, HighwayFrom s U P v :=
  (exists_congr fun _ => scalar).trans (finite_board hf P)

end LangtonsAnt.SignTrace.Grid
