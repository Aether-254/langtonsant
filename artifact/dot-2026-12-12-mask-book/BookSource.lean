import BookLive

/-!
# A true trajectory deadline from the number of available indices
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book

variable (b : Book)

def bound (m : List Bool) :=
  let p := half m.length
  tick p (p+b.card m)

variable {v : View} {m l : List Bool} {T i k : Nat}

theorem post_bounds (hm : true∈m) (hk : 0<k)
    (hi : i+k≤b.card m) (T : Nat) :
    let p := half m.length
    let U := first T (anchor m) p i
    let P := tick p k
    T≤U ∧ U≤T+b.bound m ∧ U+P≤T+anchor m+1+b.bound m := by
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
    ∃ r k i, (r,k)∈b.scan l ∧ 0<k ∧ k≤b.ceiling m ∧ i+k≤b.card m ∧
      let U := first T (anchor m) p i
      let P := tick p k
      T≤U ∧ U≤T+b.bound m ∧ U+P≤T+anchor m+1+b.bound m ∧
      Aligned v.s (chosen m r) U ∧ HighwayFrom v.s U P (vector v.s U P) ∧
      Minimal v.s P ∧ ∀ R, (Echo v.s R ↔ P∣R) ∧ (Travel v.s R ↔ P∣R) := by
  obtain ⟨r,k,i,hr,hi,ha⟩ := b.tight_cover (shrink_pattern.mpr h) hl ((shrink_size l).mpr hq)
  have hm := (stock_iff.mp hr).1
  obtain ⟨_,hk,_⟩ := pool_sound hm
  have hp := pool_least hm (shrink_primitive hq)
  obtain ⟨ht,hu,hb⟩ := b.post_bounds (pool_iff.mp hm).1 hk hi T
  refine ⟨r,k,i,by rw [b.scan_eq];exact hr,hk,b.all_hits hm,hi,ht,hu,hb,ha,ha.start hp.2.1,
    (ha.minimal _).mpr (minimal hp),fun R => ?_⟩
  exact ⟨(ha.echo R).trans (root_spectrum hp R).1,
    (ha.travel R).trans (root_spectrum hp R).2.1⟩

theorem gain (m : List Bool) :
    let p := half m.length
    b.bound m+tick p (limit p (fee m)-b.card m)=deadline m := by
  dsimp only [bound,deadline]
  rw [←tick_add,Nat.add_assoc,Nat.add_sub_of_le (b.bounded _)]

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book.post_bounds
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book.source
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book.gain
