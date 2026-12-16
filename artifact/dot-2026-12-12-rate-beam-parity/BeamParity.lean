import BeamCoverage

/-!
# Two marked parities remove every auxiliary observation; odd periods automatically qualify
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam

open Span

def Mixed (v : View) (T q : Nat) :=
  ∃ i<q, ∃ j<2*q, i%2≠j%2 ∧ v.front (T+i) ∧ v.front (T+j)

variable {v : View} {T q i j : Nat}

private theorem directions (h : i%2≠j%2) (s : State) (T : Nat) :
    arrivalX s (T+i)≠arrivalX s (T+j) := by
  rw [arrival_shift,arrival_shift]
  by_cases hi : i%2=0
  · rw [ite_eq_left hi,ite_eq_right (by omega)]
    cases arrivalX s T <;> decide
  rw [ite_eq_right hi,ite_eq_left (by omega)]
  cases arrivalX s T <;> decide

private theorem split_axes (hi : i<2*q) (hj : j<2*q) (ha : v.front (T+i))
    (hb : v.front (T+j)) (hx : arrivalX v.s (T+i)=true)
    (hy : arrivalX v.s (T+j)=false) :
    Active v T q ∧ Active v.yaw T q := by
  obtain ⟨he,_⟩ := record_axes v.s v.a v.b v.c v.d (T+i)
  obtain ⟨_,hw⟩ := record_axes v.s v.a v.b v.c v.d (T+j)
  unfold View.front at ha hb
  rw [ha,hx] at he
  rw [hb,hy] at hw
  exact ⟨⟨i,hi,he⟩,⟨j,hj,hw⟩⟩

theorem Mixed.both (hm : Mixed v T q) : Active v T q ∧ Active v.yaw T q := by
  obtain ⟨i,hi,j,hj,hp,ha,hb⟩ := hm
  have hn := directions hp v.s T
  cases he : arrivalX v.s (T+i) with
  | true =>
    exact split_axes (by omega) hj ha hb he
      (Bool.eq_false_iff.mpr (fun hf => hn (he.trans hf.symm)))
  | false =>
    have hf : arrivalX v.s (T+j)=true := by
      cases hh : arrivalX v.s (T+j) <;> simp_all
    exact split_axes hj (by omega) hb ha hf he

theorem mixed_iff (hl : v.Legit) (hm : Mixed v T q) :
    SignalCycle v.s v.a v.b v.c v.d T q ↔ Fits v T q (high T q) := by
  have hx := hm.both
  obtain ⟨_,hi,_,_,_,ha,_⟩ := hm
  exact ⟨fun hc j hj _ => hc j hj,fun hf => hf.complete hl hi ha hx.1 hx.2⟩

theorem odd_iff (hl : v.Legit) (hq : q%2=1) :
    SignalCycle v.s v.a v.b v.c v.d T q ↔
      Fits v T q (high T q) ∧ ∃ i<q, v.front (T+i) := by
  constructor
  · intro hc
    exact ⟨fun j hj _ => hc j hj,marked hc (by omega)⟩
  rintro ⟨hf,i,hi,ha⟩
  have hu : T+i<high T q := by unfold high launch;omega
  have hb : v.front (T+(i+q)) := by
    rw [←Nat.add_assoc]
    exact (Bool.eq_iff_iff.mp (hf (T+i) (by omega) hu)).mpr ha
  have hm : Mixed v T q := ⟨i,hi,i+q,by omega,by omega,ha,hb⟩
  exact (mixed_iff hl hm).mpr hf

end LangtonsAnt.FinitePassage.Pulse.Beam

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Mixed.both
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.mixed_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.odd_iff
