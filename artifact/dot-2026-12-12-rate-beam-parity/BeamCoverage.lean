import BeamSupport

/-!
# Saturating a sampled mask by movement support instead of magnitude
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam

open Span

def Covers (v : View) (T q : Nat) (w : Point) :=
  (w.1≠0 → Active v T q) ∧ (w.2≠0 → Active v.yaw T q)

variable {v : View} {T q R U k d i j : Nat} {w : Point}

theorem yaw_cycle (h : SignalCycle v.s v.a v.b v.c v.d T q) :
    SignalCycle v.yaw.s v.yaw.a v.yaw.b v.yaw.c v.yaw.d T q := by
  intro t ht
  exact Bool.eq_iff_iff.mpr ((v.yaw_front _).trans
    ((Bool.eq_iff_iff.mp (h t ht)).trans (v.yaw_front _).symm))

theorem Fits.coverage (hf : Fits v T q R) (ht : T≤U) (hr : U+tick q k+tick q k≤R)
    (hq : 0<q) (hk : 0<k) (h : HighwayFrom v.s U (tick q k) w) :
    SignalCycle v.s v.a v.b v.c v.d T q ↔ Covers v T q w := by
  constructor
  · intro hc
    exact ⟨moved_active hc hq h,moved_active (yaw_cycle hc) hq (h.rotate .east)⟩
  rintro ⟨hx,hy⟩
  have hp : 0<tick q k := Nat.mul_pos (by omega) hk
  have hh : ReadyPair v U (tick q k) w :=
    ⟨hf.ready ht hr hq hk h hx,hf.yaw.ready ht hr hq hk (h.rotate .east) hy⟩
  exact cycle_extend hf hp (by omega) hr (cycle_of_ready h hp (Nat.le_refl _) hh)

theorem Fits.support_test (hf : Fits v T q (high T q)) (hl : v.Legit)
    (hd : d<q) (hm : v.front (T+d)) (hi : i<j) (hj : j≤budget q)
    (he : name v (T+d) q i=name v (T+d) q j) :
    SignalCycle v.s v.a v.b v.c v.d T q ↔
      Covers v T q (vector v.s (first T d q i) (span q i j)) := by
  obtain ⟨_,ht,hr,_,hh,_⟩ := hf.measured hl hd hm hi hj he
  exact hf.coverage (k:=j-i) ht hr (by omega) (by omega) hh

theorem Fits.complete (hf : Fits v T q (high T q)) (hl : v.Legit)
    (hd : d<q) (hm : v.front (T+d)) (hx : Active v T q) (hy : Active v.yaw T q) :
    SignalCycle v.s v.a v.b v.c v.d T q := by
  obtain ⟨i,j,hi,hj,he⟩ := duplicate (run v.s (launch (T+d) q)) q
  exact (hf.support_test hl hd hm hi hj he).mpr ⟨fun _ => hx,fun _ => hy⟩

end LangtonsAnt.FinitePassage.Pulse.Beam

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.yaw_cycle
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Fits.coverage
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Fits.support_test
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Fits.complete
