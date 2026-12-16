import TipPhase

/-!
# The observed spacing is primitive even for later starting times
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip

open Span
variable {v : View} {m t q P u : Nat} {w : Point}

theorem Train.cycle (h : Train v t q) (hq : 0<q) :
    SignalCycle v.s v.a v.b v.c v.d t q :=
  Phased.cycle ⟨0,hq,by simp,h⟩

/-- Unlike a decision about a specified start, this conclusion about
periods quantifies over all possible later starts. -/
theorem Train.periods (h : Train v t q) (hq : 0<q) (p : Nat) :
    (∃ u, SignalCycle v.s v.a v.b v.c v.d u p) ↔ q∣p := by
  constructor
  · rintro ⟨U,hU⟩
    have hp := Nat.le_mul_of_pos_left U hq
    have he := hU (t+q*U) (by omega)
    have ht := (h (q*U+p)).mp (by
      unfold View.front
      rw [←Nat.add_assoc,he]
      exact (h (q*U)).mpr (Nat.mul_mod_right q U))
    rw [Nat.mul_add_mod] at ht
    exact Nat.dvd_of_mod_eq_zero ht
  rintro ⟨k,rfl⟩
  exact ⟨t,fun _ hu => (h.cycle hq).iterate hu k⟩

theorem Train.mass (h : Train v t q) (hq : 0<q) :
    (events v.s v.a v.b v.c v.d t q).length=1 := by
  have hp := (h.cycle hq).positive hq (Nat.le_refl t)
  have hn : (events v.s v.a v.b v.c v.d t q).Nodup :=
    List.Nodup.sublist List.filter_sublist List.nodup_range
  have hs : events v.s v.a v.b v.c v.d t q ⊆ [0] := by
    intro j hj
    obtain ⟨hm,hv⟩ := List.mem_filter.mp hj
    have he := (h j).mp hv
    rw [Nat.mod_eq_of_lt (List.mem_range.mp hm)] at he
    exact List.mem_singleton.mpr he
  exact Nat.le_antisymm (hn.length_le_of_subset hs) hp

/-- Applies to any physical translating period, including periods not
known to the observer. No upper bound on the spacing is needed. -/
theorem Train.travels (h : Train v t q) (ho : q%2≠0) (hh : HighwayFrom v.s u P w) :
    w.1.natAbs=w.2.natAbs ∧ P=q*(2*w.1.natAbs) := by
  have hq : 0<q := by omega
  have he := (h.cycle hq).odd_diagonal ho hh
  have hb := (h.cycle hq).mass hq hh (Nat.le_refl t)
  rw [h.mass hq,Nat.mul_one,←he,←Nat.two_mul] at hb
  exact ⟨he,hb⟩

theorem accepted_periods (hm : 0<m) (hl : v.Legit)
    (h : findPhase (marks v) t m=true) (p : Nat) :
    (∃ u, SignalCycle v.s v.a v.b v.c v.d u p) ↔ delay m∣p := by
  obtain ⟨_,_,_,ha⟩ := (findPhase_iff hm hl).mp h
  exact ha.periods (by unfold delay;omega) p

theorem accepted_drift (hm : 0<m) (hl : v.Legit)
    (h : findPhase (marks v) t m=true) (hh : HighwayFrom v.s u P w) :
    w.1.natAbs=w.2.natAbs ∧ P=delay m*(2*w.1.natAbs) := by
  obtain ⟨_,_,_,ha⟩ := (findPhase_iff hm hl).mp h
  exact ha.travels (by unfold delay;omega) hh

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Train.periods
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Train.mass
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Train.travels
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.accepted_periods
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.accepted_drift
