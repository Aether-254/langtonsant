import PunchTriangle

/-!
# Uniform saving and a tightened hit index for every retained pair
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch

variable {m l : List Bool} {r k p a : Nat}

theorem ten (ha : 0<a) (hh : 21*a≤p) : 10≤gaps p a := by
  by_cases he : gaps p a≤9
  · have := (gaps_iff ha).mp he
    unfold retreat at this
    omega
  omega

theorem saving (ha : 0<a) (hh : 21*a≤p) :
    width p a+20≤window p a ∧ cap p a*1048576≤limit p a := by
  have hd := ten ha hh
  have he := exact_length p a
  rw [positions_size] at he
  refine ⟨by omega,?_⟩
  rw [←index_factor,show 1048576=4^10 by decide]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hd)

theorem guarded (hm : true∈m) (he : admissible m 0) (ho : admissible m 1) :
    let p := half m.length
    let a := fee m
    10≤gaps p a ∧ width p a+20≤window p a ∧ count m*1048576≤limit p a := by
  have ha : 0<fee m := by
    have := amount_pos hm
    have hs := (split_fees m).1
    rw [fee_max]
    omega
  have hp : 21*fee m≤half m.length := by
    rw [fee_max]
    have hh := he.1
    have hv := ho.1
    omega
  exact ⟨ten ha hp,saving ha hp⟩

def maxHit (m : List Bool) := if m.length%2=0 then count m else count m/2

theorem hit_limit (h : (r,k)∈pool (shrink l)) : k≤maxHit (shrink l) := by
  let m := shrink l
  have hq : 0<m.length := (pool_sound h).1
  have hh : OccursWith l (tick (half m.length) k) :=
    roster_iff.mp (List.mem_map.mpr ⟨(r,k),h,rfl⟩)
  have he : 2*half m.length*k≤m.length*count m := compressed_price hh
  change k≤maxHit m
  unfold maxHit
  split
  · next ho =>
    rw [show 2*half m.length=m.length by rw [half,ite_eq_left ho];omega] at he
    exact Nat.le_of_mul_le_mul_left he hq
  next ho =>
    rw [half,ite_eq_right ho,Nat.mul_comm 2 m.length,Nat.mul_assoc] at he
    have := Nat.le_of_mul_le_mul_left he hq
    omega

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.ten
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.saving
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.guarded
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.hit_limit
