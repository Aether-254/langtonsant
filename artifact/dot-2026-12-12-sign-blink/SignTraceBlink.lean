import SignBlinkGains

/-!
# Equivalent tail laws

An isolated appearance may last many shifts. We require the first
zero and one to be consecutive in the witness below, not the second
one and zero. The finite-support hypothesis enters only in the final
step from the reset geometry to a physical ant period.
-/

namespace LangtonsAnt.SignTrace.Grid.Blink

def Pulse (s : State) (T P : Nat) :=
  ∃ i j n, T≤i ∧ i<j ∧ 0<n ∧ ¬Meets s i j ∧ Meets s (i+P) (j+P) ∧
    ¬Meets s (i+P+P*n) (j+P+P*n)

variable {s : State} {T P : Nat}

theorem no_pulse : NoPulse s T P ↔ ¬Pulse s T P := by
  rw [gains]
  constructor
  · rintro h ⟨i,j,n,hi,hj,_,hn,he,hb⟩
    exact hb (h i j hi (by omega) hn he _ (Nat.dvd_mul_right P n))
  intro hh i j hi hj hn he b hb
  obtain ⟨n,rfl⟩ := hb
  by_cases hl : 0<n
  · apply Classical.byContradiction
    intro hx
    apply hh
    by_cases ho : i<j
    · exact ⟨i,j,n,hi,ho,hl,hn,he,hx⟩
    have hp : j<i := by
      apply Nat.lt_of_le_of_ne (by omega)
      intro h
      exact hn (by rw [h];rfl)
    exact ⟨j,i,n,hj,hp,hl,Ne.symm hn,Eq.symm he,Ne.symm hx⟩
  rwa [show n=0 by omega,Nat.mul_zero,Nat.add_zero,Nat.add_zero]

theorem backwards (he : Equal s s T (T+P)) : Reverse s T P := by
  intro i j hi hj hh
  obtain ⟨a,rfl⟩ := Nat.le.dest hi
  obtain ⟨b,rfl⟩ := Nat.le.dest hj
  apply (partition.mp he a b).mpr
  rw [show T+P+a=T+a+P by omega,show T+P+b=T+b+P by omega]
  exact hh

theorem joint {d : Nat} (h : NoPulse s T P) (hp : 0<P) (hd : d∣P) (h4 : d∣4) :
    ∃ W L M, Width s T P W ∧ Log s T P L ∧ L.Nodup ∧ L.length≤P*(W/4) ∧
      Roster s (start T L) P M ∧ M.Nodup ∧ 2*M.length≤P*(P/d-1) ∧
      (∀ V, T≤V → (Forward s V P ↔ start T L≤V)) ∧
      (∀ V, T≤V → (Equal s s V (V+P) ↔ start (start T L) M≤V)) := by
  obtain ⟨W,hw⟩ := width (transient h hp) T P
  obtain ⟨L,hn,hl,hr⟩ := losses h hp hw
  have ht := (cutoff.mp (Nat.le_refl (start T L))).1
  have hf := (settle hr ht).mpr (Nat.le_refl _)
  obtain ⟨M,hm,hu,hg⟩ := mergers hf hp hd h4
  refine ⟨W,L,M,hw,hr,hn,hl,hg,hm,hu,fun _ => settle hr,?_⟩
  intro V hv
  constructor
  · intro he
    exact (stable hf hg ((settle hr hv).mp (next he))).mp he
  intro he
  exact (stable hf hg (cutoff.mp he).1).mpr he

theorem forward_iff : (∃ T, NoPulse s T P) ↔ ∃ T, Forward s T P := by
  constructor
  · rintro ⟨T,h⟩
    by_cases hp : 0<P
    · obtain ⟨V,_,hv⟩ := forward_tail h hp
      exact ⟨V,hv⟩
    rw [show P=0 by omega]
    exact ⟨T,fun _ _ _ _ he => he⟩
  exact fun ⟨T,h⟩ => ⟨T,from_forward h⟩

theorem reverse_iff : (∃ T, Reverse s T P) ↔ ∃ T, Forward s T P := by
  constructor
  · exact fun ⟨T,h⟩ => forward_iff.mp ⟨T,from_reverse h⟩
  intro h
  obtain ⟨T,he⟩ := metric.mp h
  exact ⟨T,backwards he⟩

theorem translation_iff (hf : Delta.ActiveFinite s) (P : Nat) :
    (∃ T, NoPulse s T P) ↔ ∃ U v, HighwayFrom s U P v :=
  forward_iff.trans (criterion hf)

theorem forever (hf : FiniteSupport s.board) (P : Nat) :
    (¬∃ U v, HighwayFrom s U P v) ↔ ∀ T, Pulse s T P := by
  rw [←translation_iff (active hf)]
  constructor
  · exact fun hn T => Classical.byContradiction (fun h => hn ⟨T,no_pulse.mpr h⟩)
  rintro h ⟨T,ht⟩
  exact no_pulse.mp ht (h T)

end LangtonsAnt.SignTrace.Grid.Blink
