import ReturnCode

/-!
# The exact post-period bit test and its selected onset
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

open Span

structure Visible (v : View) (l : List Bool) (d P : Nat) : Prop where
  full : count v P P=mileage (vector v.s 0 P)
  bits : ∀ j<P, lamp v (P+j)=atBit l (d+1+j)

def seen (v : View) (l : List Bool) (d P : Nat) : Bool :=
  (count v P P == mileage (vector v.s 0 P)) &&
    (List.range P).all fun j => lamp v (P+j) == atBit l (d+1+j)

variable {v : View} {l : List Bool} {d P n : Nat}

theorem seen_iff : seen v l d P=true ↔ Visible v l d P := by
  simp only [seen,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.full,h.bits⟩⟩

theorem offset (hd : d<2*half l.length) (hp : l.length∣P) (n : Nat) :
    atBit l (d+1+((2*half l.length-d-1+n)%P))=atBit l n := by
  unfold atBit
  let j := 2*half l.length-d-1+n
  have he : (d+1+j%P)%l.length=(d+1+j)%l.length := by
    rw [←Nat.add_mod_mod (d+1) (j%P),Nat.mod_mod_of_dvd j hp,Nat.add_mod_mod]
  obtain ⟨k,hk⟩ := half_dvd l.length
  rw [he,show d+1+j=n+2*half l.length by unfold j;omega,hk,Nat.add_mul_mod_self_left]

theorem Visible.sound (h : Visible v l d P) (hd : d<2*half l.length) (hp : 0<P)
    (hm : l.length∣P) (hh : HighwayFrom v.s 0 P (vector v.s 0 P)) :
    Pattern v (P+(2*half l.length-d-1)) l := by
  have he := cycle_iff_mass (v:=v) hh hp (Nat.le_refl 0)
  rw [Nat.zero_add] at he
  have hc := he.mpr h.full
  intro n
  let j := 2*half l.length-d-1+n
  have hg : P+(2*half l.length-d-1)+n=P+j%P+P*(j/P) := by
    have := Nat.div_add_mod j P
    rw [Nat.add_assoc]
    change P+j=_
    omega
  rw [hg]
  exact (hc.iterate (Nat.le_add_right P (j%P)) (j/P)).trans
    ((h.bits _ (Nat.mod_lt j hp)).trans (offset hd hm n))

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.seen_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.offset
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Visible.sound
