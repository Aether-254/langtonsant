import BeamMasks

/-!
# Any one fingerprint collision suffices for the exact signal test
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam

open Span

def first (T d q i : Nat) := launch (T+d) q+tick q i

def span (q i j : Nat) := tick q (j-i)

/-- The extra comparison is purely finite: one observed post displacement
versus the number of marks over the very next block of that length. -/
def Balanced (v : View) (T q d i j : Nat) : Prop :=
  let U := first T d q i
  let P := span q i j
  count v (U+P) P=mileage (vector v.s U P)

def Certified (v : View) (T q : Nat) :=
  Fits v T q (high T q) ∧ ∃ d<q, v.front (T+d) ∧
    ∃ i j, i<j ∧ j≤budget q ∧ name v (T+d) q i=name v (T+d) q j ∧ Balanced v T q d i j

variable {v : View} {T q d i j U P : Nat} {w : Point}

theorem vector_eq (h : HighwayFrom v.s U P w) : vector v.s U P=w := by
  unfold vector
  rw [(h U (Nat.le_refl _)).1]
  apply Prod.ext <;> simp only [subPoint] <;> omega

theorem Fits.measured (hf : Fits v T q (high T q)) (hl : v.Legit)
    (hd : d<q) (hm : v.front (T+d)) (hi : i<j) (hj : j≤budget q)
    (he : name v (T+d) q i=name v (T+d) q j) :
    let U := first T d q i
    let P := span q i j
    let w := vector v.s U P
    0<P ∧ T≤U ∧ U+P+P≤high T q ∧ (j-i≤w.1.natAbs ∨ j-i≤w.2.natAbs) ∧
      HighwayFrom v.s U P w ∧ ∀ r, readColor v.s (U+r)=readColor v.s (U+r+P) := by
  obtain ⟨w,hw,hh,hr⟩ := (hf.spokes hd hm).collision (by omega) hl hi hj he
  dsimp only [first,span]
  rw [vector_eq hh]
  exact ⟨Nat.mul_pos (by omega) (by omega),by unfold launch;omega,
    two_blocks hd hi hj,hw,hh,hr⟩

theorem Fits.test (hf : Fits v T q (high T q)) (hl : v.Legit)
    (hd : d<q) (hm : v.front (T+d)) (hi : i<j) (hj : j≤budget q)
    (he : name v (T+d) q i=name v (T+d) q j) :
    SignalCycle v.s v.a v.b v.c v.d T q ↔ Balanced v T q d i j := by
  obtain ⟨hp,ht,hr,_,hh,_⟩ := hf.measured hl hd hm hi hj he
  exact cycle_by_mass hh hp ht hr hf (by omega)

theorem exact_cycle (hl : v.Legit) (hq : 0<q) :
    SignalCycle v.s v.a v.b v.c v.d T q ↔ Certified v T q := by
  constructor
  · intro h
    have hf : Fits v T q (high T q) := fun t ht _ => h t ht
    obtain ⟨d,hd,hm⟩ := marked h hq
    obtain ⟨i,j,hi,hj,he⟩ := duplicate (run v.s (launch (T+d) q)) q
    exact ⟨hf,d,hd,hm,i,j,hi,hj,he,(hf.test hl hd hm hi hj he).mp h⟩
  rintro ⟨hf,d,hd,hm,i,j,hi,hj,he,hb⟩
  exact (hf.test hl hd hm hi hj he).mpr hb

end LangtonsAnt.FinitePassage.Pulse.Beam

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.vector_eq
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Fits.measured
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Fits.test
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.exact_cycle
