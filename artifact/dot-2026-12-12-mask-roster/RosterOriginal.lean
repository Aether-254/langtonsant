import RosterIndex

/-!
# Location of the genuine physical root on each original trajectory
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

def deadline (m : List Bool) :=
  let p := half m.length
  tick p (p+limit p (fee m))

variable {v : View} {m l : List Bool} {T i k : Nat}

theorem within (hm : true∈m) (hk : 0<k)
    (hi : i+k≤limit (half m.length) (fee m)) (T : Nat) :
    let p := half m.length
    let U := first T (anchor m) p i
    let P := tick p k
    T≤U ∧ U≤T+deadline m ∧ U+P≤T+anchor m+1+deadline m := by
  let p := half m.length
  have hd := (anchor_data hm).1
  have hh := tick_mono p hi
  have hs : 2*p≤tick p k := Nat.le_mul_of_pos_right _ hk
  unfold deadline first launch
  dsimp only
  rw [tick_add]
  rw [tick_add] at hh
  unfold p at hs hh
  omega

/-- Individual source coverage. The returned pair can depend on the
trajectory, not just on its untagged mask. The displayed U uses the
compressed mask's selected marked offset and is not asserted earliest. -/
theorem original (h : Pattern v T l) (hl : v.Legit) (hq : 0<l.length) :
    let m := shrink l
    let p := half m.length
    ∃ r k i, (r,k)∈pool m ∧ 0<k ∧ i+k≤limit p (fee m) ∧
      let U := first T (anchor m) p i
      let P := tick p k
      T≤U ∧ U≤T+deadline m ∧ U+P≤T+anchor m+1+deadline m ∧
      Aligned v.s (chosen m r) U ∧ HighwayFrom v.s U P (vector v.s U P) ∧
      Minimal v.s P ∧ ∀ R, (Echo v.s R ↔ P∣R) ∧ (Travel v.s R ↔ P∣R) := by
  obtain ⟨r,k,i,hr,hi,ha⟩ := cover (shrink_pattern.mpr h) hl ((shrink_size l).mpr hq)
  obtain ⟨_,hk,_⟩ := pool_sound hr
  have hp := pool_least hr (shrink_primitive hq)
  obtain ⟨ht,hu,hb⟩ := within (pool_iff.mp hr).1 hk hi T
  refine ⟨r,k,i,hr,hk,hi,ht,hu,hb,ha,ha.start hp.2.1,
    (ha.minimal _).mpr (minimal hp),fun R => ?_⟩
  exact ⟨(ha.echo R).trans (root_spectrum hp R).1,
    (ha.travel R).trans (root_spectrum hp R).2.1⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.within
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.original
