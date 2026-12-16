import BeamCarry

/-!
# On the sampled physical clock, the only missing information is which axes move
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam

open Span

variable {v : View} {T q R U k : Nat} {w : Point}

theorem Fits.exposed (hf : Fits v T q R) (ht : T≤U) (hr : U+tick q k+tick q k≤R)
    (hq : 0<q) (hk : 0<k) (h : HighwayFrom v.s U (tick q k) w) (ha : Active v T q) :
    w.1≠0 ∧ Reached v.s v.a v.b U (tick q k) w.1 := by
  have hp : 2*q≤tick q k := Nat.le_mul_of_pos_right _ hk
  obtain ⟨n,hn,hu,he⟩ := hf.place ht (by omega) ha
  exact repeated_column h hn (by omega) he ((hf.carry (by omega) (by omega) hq).trans he)

theorem Fits.ready (hf : Fits v T q R) (ht : T≤U) (hr : U+tick q k+tick q k≤R)
    (hq : 0<q) (hk : 0<k) (h : HighwayFrom v.s U (tick q k) w)
    (ha : w.1≠0 → Active v T q) : Reached v.s v.a v.b U (tick q k) w.1 := by
  by_cases hw : w.1=0
  · exact ⟨fun hm => by omega,fun hm => by omega⟩
  exact (hf.exposed ht hr hq hk h (ha hw)).2

theorem moved_active (hc : SignalCycle v.s v.a v.b v.c v.d T q)
    (hq : 0<q) {P : Nat} (h : HighwayFrom v.s U P w) (hw : w.1≠0) :
    Active v T q := by
  apply Classical.byContradiction
  intro hn
  have quiet (n : Nat) (ht : T≤n) : newColumn v.s v.a v.b n=false := by
    let d := (n-T)%(2*q)
    let k := (n-T)/(2*q)
    have he : T+d+tick q k=n := by
      unfold d tick k
      have := Nat.div_add_mod (n-T) (2*q)
      omega
    have hf : Fits v T q n := fun t ht _ => hc t ht
    have hm := hf.carry (Nat.le_add_right T d) (Nat.le_of_eq he) hq
    rw [he] at hm
    exact Bool.eq_false_iff.mpr (fun hh => hn ⟨d,Nat.mod_lt _ (by omega),hm.symm.trans hh⟩)
  obtain ⟨A,_,ha⟩ := width_transport h v.a v.b
  have hh (n : Nat) : width v.s v.a v.b (T+A+n)=width v.s v.a v.b (T+A) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [←Nat.add_assoc,width_step,quiet _ (by omega),ih];simp
  have he := hh P
  rw [ha _ (by omega)] at he
  omega

end LangtonsAnt.FinitePassage.Pulse.Beam

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Fits.exposed
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Fits.ready
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.moved_active
