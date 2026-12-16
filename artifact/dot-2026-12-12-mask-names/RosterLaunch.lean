import RosterPhase

/-!
# Every chosen post of a fully repeating source passes at its true stride
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

open RootWord

variable {s t : State} {m w : List Bool} {T U i k r : Nat} {v : View}

theorem Timed.later (h : Timed s T w) (hu : T≤U) (ha : Aligned s t U) :
    ReadPeriod w.length (readColor t) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hu
  intro n
  rw [←ha,←ha,Nat.add_assoc T j (n+w.length),Nat.add_assoc T j n,h,h,←Nat.add_assoc]
  exact cyclic w (j+n)

theorem post_accept (hm : Primitive m) (hl : v.Legit) (h : Pattern v T m)
    (hw : Primitive w) (ht : Timed v.s T w)
    (hk : 0<k) (hb : k≤limit (half m.length) (fee m))
    (hp : w.length=tick (half m.length) k)
    (hr : r<limit (half m.length) (fee m))
    (hu : U=first T (anchor m) (half m.length) i)
    (hx : Rail (run v.s U) (half m.length) (fee m))
    (hc : Copy (run v.s U) (chosen m r)) :
    (r,k)∈pool m ∧ Aligned v.s (chosen m r) U := by
  let p := half m.length
  let d := anchor m
  let a := fee m
  have ho : Occurs m := ⟨hm.1,v,T,hl,h⟩
  have ha : Aligned v.s (chosen m r) U := by
    intro n
    rw [←read_at]
    exact hc.color n
  have he : U=T+(d+1)+tick p (p+i) := by
    rw [hu,tick_add];unfold first launch d p;omega
  have hread := ht.later (by omega : T≤U) ha
  rw [hp] at hread
  have hj : Matches (chosen m r) p a k := fun n _ => (hread n).symm
  have hclean : Clean m p a d r := by
    refine ⟨⟨k,hk,hb,hj⟩,?_⟩
    intro j hj hs
    have hpass := rail_pass (keep_rail hc hx) hj hs
    exact ⟨hpass,visible_copy h hl hm.1 he hc hpass.positive hpass.sound.1⟩
  obtain ⟨j,hj⟩ := clean_success hclean
  have hpool : (r,j)∈pool m := pool_iff.mpr ⟨ho.mark,price ho 0,price ho 1,hr,hj⟩
  have hmin := minimal (pool_least hpool hm)
  have hperiod := hmin.unique ((ha.minimal _).mp (ht.minimal hw))
  rw [hp] at hperiod
  have hpos := half_pos hm.1
  have heq : j=k := Nat.mul_left_cancel (by omega : 0<2*half m.length) hperiod
  exact ⟨heq ▸ hpool,ha⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Timed.later
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.post_accept
