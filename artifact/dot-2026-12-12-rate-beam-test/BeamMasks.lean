import BeamMass

/-!
# Finite-prefix propagation of arbitrary mask periods
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam

open Span

/-- Compare departures j and j+q for all T ≤ j < R. -/
def Fits (v : View) (T q R : Nat) := ∀ j, T≤j → j<R → lamp v (j+q)=lamp v j

def high (T q : Nat) := launch (T+q) q + tick q (2*budget q+depth q)

variable {v : View} {T t q d i j B R P U : Nat} {w : Point}

theorem cycle_extend (h : Fits v T q R) (hp : 0<P) (hb : T≤B) (hr : B+P≤R)
    (hc : SignalCycle v.s v.a v.b v.c v.d B P) :
    SignalCycle v.s v.a v.b v.c v.d T q := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases ha : n<R
    · exact h _ hn ha
    have he := ih (n-P) (by omega) (by omega)
    have hh := hc (n-P+q) (by omega)
    rw [Nat.add_right_comm,Nat.sub_add_cancel (by omega)] at hh
    have hu := hc (n-P) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hu
    exact hh.trans (he.trans hu.symm)

theorem cycle_by_mass (h : HighwayFrom v.s U P w) (hp : 0<P) (ht : T≤U)
    (hr : U+P+P≤R) (hf : Fits v T q R) (hq : 0<q) :
    SignalCycle v.s v.a v.b v.c v.d T q ↔ count v (U+P) P=mileage w :=
  ⟨observed_mass h hq (by omega),fun hm => cycle_extend hf hp (by omega) hr
    ((cycle_iff_mass h hp (Nat.le_refl _)).mpr hm)⟩

theorem tick_mono (q : Nat) (h : i≤j) : tick q i≤tick q j :=
  Nat.mul_le_mul_left (2*q) h

theorem final_sample (hd : d<q) :
    T+d+tick q (q+samples q)<high T q := by
  have hm := tick_mono q (show samples q≤2*budget q+depth q by unfold samples;omega)
  rw [tick_add]
  unfold high launch
  omega

theorem two_blocks (hd : d<q) (hi : i<j) (hj : j≤budget q) :
    let U := launch (T+d) q+tick q i
    let P := tick q (j-i)
    U+P+P≤high T q := by
  dsimp only
  rw [Nat.add_assoc _ (tick q i) _,pair_tick q (Nat.le_of_lt hi),Nat.add_assoc,
    ←tick_add]
  have hm := tick_mono q (show j+(j-i)≤2*budget q+depth q by omega)
  unfold high launch
  omega

theorem Fits.spokes (h : Fits v T q (high T q)) (hd : d<q) (he : v.front (T+d)) :
    Spokes v (T+d) q (q+samples q) := by
  intro i hi
  induction i with
  | zero => exact he
  | succ i ih =>
    have hu := tick_mono q hi
    have hh := final_sample (T:=T) hd
    rw [tick_succ] at hu ⊢
    have hw := h (T+d+tick q i) (by omega) (by omega)
    have hz := h (T+d+tick q i+q) (by omega) (by omega)
    change lamp v _=true
    rw [show T+d+(tick q i+2*q)=T+d+tick q i+q+q by omega,hz,hw]
    exact ih (by omega)

theorem marked (h : SignalCycle v.s v.a v.b v.c v.d T q) (hq : 0<q) :
    ∃ d<q, v.front (T+d) := by
  obtain ⟨d,hd⟩ := List.length_pos_iff_exists_mem.mp (h.positive hq (Nat.le_refl T))
  obtain ⟨he,hh⟩ := List.mem_filter.mp hd
  exact ⟨d,List.mem_range.mp he,hh⟩

end LangtonsAnt.FinitePassage.Pulse.Beam

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.cycle_extend
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.cycle_by_mass
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.tick_mono
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.final_sample
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.two_blocks
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Fits.spokes
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.marked
