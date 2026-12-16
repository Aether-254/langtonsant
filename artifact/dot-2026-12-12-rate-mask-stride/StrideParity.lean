import StrideSide

/-!
# Mark fees in the shortest even multiple of the proposed period
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride

open Span

/-- The shortest positive even multiple of q is 2·half q. -/
def half (q : Nat) := if q%2=0 then q/2 else q

def atBit (l : List Bool) (i : Nat) := l[i%l.length]?.getD false

def offsets (l : List Bool) (b : Nat) :=
  (List.range (2*half l.length)).filter (fun i => atBit l i && decide (i%2=b))

def speed (l : List Bool) (d : Nat) := (offsets l (d%2)).length

variable {l : List Bool} {v : View} {T q n d : Nat}

theorem half_pos (hq : 0<q) : 0<half q := by unfold half;split <;> omega

theorem half_dvd (q : Nat) : q∣2*half q := by
  unfold half
  split
  · rw [show 2*(q/2)=q by omega];exact Nat.dvd_refl _
  exact Nat.dvd_mul_left _ _

theorem shortest (hn : 0<n) (hd : q∣2*n) : half q≤n := by
  obtain ⟨k,hk⟩ := hd
  have hp : 0<q*k := by omega
  have hk' := Nat.pos_of_mul_pos_left hp
  unfold half
  split
  · have := Nat.le_mul_of_pos_right q hk'
    omega
  have hh : 2≤k := by
    by_cases he : k=1
    · rw [he,Nat.mul_one] at hk
      omega
    omega
  have := Nat.mul_le_mul_left q hh
  omega

theorem clock (h : Pattern v T l) :
    SignalCycle v.s v.a v.b v.c v.d T (2*half l.length) := by
  obtain ⟨k,he⟩ := half_dvd l.length
  rw [he]
  exact fun t ht => h.cycle.iterate ht k

theorem charge (h : Pattern v T l) (he : v.facing (T+d+tick (half l.length) (half l.length))=.east) :
    rise v.s v.a v.b T (2*half l.length)=speed l d := by
  have hx : arrivalX v.s (T+d)=true := by
    change (v.facing _).horizontal=true
    rw [←same_axis v (T+d) (half l.length) (half l.length),he];rfl
  rw [column_count]
  unfold speed offsets columnTicks
  apply congrArg List.length
  apply List.filter_congr
  intro i _
  have ha : arrivalX v.s (T+i)=decide (i%2=d%2) := by
    rw [arrival_shift] at hx ⊢
    rw [Bool.eq_iff_iff,decide_eq_true_eq]
    split at hx <;> split <;> cases hh : arrivalX v.s T <;> simp [hh] at hx ⊢ <;> omega
  rw [(record_axes _ _ _ v.c v.d _).1,ha]
  exact congrArg (fun c => c && decide (i%2=d%2)) (h i)

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.half_pos
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.half_dvd
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.shortest
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.clock
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.charge
