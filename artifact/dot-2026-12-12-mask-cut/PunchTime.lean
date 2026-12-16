import PunchOrigin

/-!
# Tighter deadline on the genuine trajectory itself
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch

def bound (m : List Bool) :=
  let p := half m.length
  tick p (p+count m)

variable {v : View} {m l : List Bool} {T i k : Nat}

theorem post_bounds (hm : true∈m) (hk : 0<k)
    (hi : i+k≤count m) (T : Nat) :
    let p := half m.length
    let U := first T (anchor m) p i
    let P := tick p k
    T≤U ∧ U≤T+bound m ∧ U+P≤T+anchor m+1+bound m := by
  let p := half m.length
  have hd := (anchor_data hm).1
  have hh := tick_mono p hi
  have hs : 2*p≤tick p k := Nat.le_mul_of_pos_right _ hk
  unfold bound first launch
  dsimp only
  rw [tick_add]
  rw [tick_add] at hh
  unfold p at hs hh
  omega

/-- Individual source coverage. The returned pair can depend on the
trajectory, not just on its untagged mask. The displayed U uses the
compressed mask's selected marked offset and is not asserted earliest. -/
theorem source (h : Pattern v T l) (hl : v.Legit) (hq : 0<l.length) :
    let m := shrink l
    let p := half m.length
    ∃ r k i, (r,k)∈fastPool l ∧ 0<k ∧ k≤maxHit m ∧ i+k≤count m ∧
      let U := first T (anchor m) p i
      let P := tick p k
      T≤U ∧ U≤T+bound m ∧ U+P≤T+anchor m+1+bound m ∧
      Aligned v.s (chosen m r) U ∧ HighwayFrom v.s U P (vector v.s U P) ∧
      Minimal v.s P ∧ ∀ R, (Echo v.s R ↔ P∣R) ∧ (Travel v.s R ↔ P∣R) := by
  obtain ⟨r,k,i,hr,hi,ha⟩ := tight_cover (shrink_pattern.mpr h) hl ((shrink_size l).mpr hq)
  have hm := (thin_iff.mp hr).1
  obtain ⟨_,hk,_⟩ := pool_sound hm
  have hp := pool_least hm (shrink_primitive hq)
  obtain ⟨ht,hu,hb⟩ := post_bounds (pool_iff.mp hm).1 hk hi T
  refine ⟨r,k,i,by rw [fastPool_eq];exact hr,hk,hit_limit hm,hi,ht,hu,hb,ha,ha.start hp.2.1,
    (ha.minimal _).mpr (minimal hp),fun R => ?_⟩
  exact ⟨(ha.echo R).trans (root_spectrum hp R).1,
    (ha.travel R).trans (root_spectrum hp R).2.1⟩

theorem bound_lt (ho : Occurs m) : bound m < deadline m := by
  let p := half m.length
  have hp : 0<2*p := Nat.lt_of_le_of_lt (Nat.zero_le _) (anchor_data ho.mark).1
  have hz : 0<count m := Nat.pow_pos (by decide)
  have hs := (guarded ho.mark (price ho 0) (price ho 1)).2.2
  exact Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left (by omega) _) hp

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.post_bounds
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.source
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.bound_lt
