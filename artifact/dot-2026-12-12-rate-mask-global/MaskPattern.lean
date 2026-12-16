import MaskSource

/-!
# Exact ordered nonempty masks, with the observation phase pinned to the first bit
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks

open Span

def Pattern (v : View) (T : Nat) (l : List Bool) :=
  ∀ n, lamp v (T+n)=l[n%l.length]?.getD false

def Occurs (l : List Bool) :=
  0<l.length ∧ ∃ (v : View) (T : Nat), v.Legit ∧ Pattern v T l

/-- A marked offset d launches the following arrival at phase d+1.
After waiting 2qN ticks, compensate exactly to recover phase zero. -/
def stamp (q d : Nat) := tick q (budget q)+(q-d-1)

variable {l : List Bool} {v : View} {T q i d : Nat}

theorem Pattern.cycle (h : Pattern v T l) :
    SignalCycle v.s v.a v.b v.c v.d T l.length := by
  intro t ht
  change lamp v _=lamp v _
  rw [←Nat.add_sub_of_le ht,Nat.add_assoc,h,h,Nat.add_mod_right]

theorem Pattern.phase (h : Pattern v T l) (hd : d<l.length) :
    lamp v (T+d)=l[d]?.getD false := by rw [h,Nat.mod_eq_of_lt hd]

theorem Pattern.yaw (h : Pattern v T l) : Pattern v.yaw T l := by
  intro i
  rw [←h]
  exact Bool.eq_iff_iff.mpr (v.yaw_front _)

theorem pattern_iff (hq : 0<l.length) :
    Pattern v T l ↔ SignalCycle v.s v.a v.b v.c v.d T l.length ∧
      ∀ i<l.length, lamp v (T+i)=l[i]?.getD false := by
  refine ⟨fun h => ⟨h.cycle,fun _ hi => h.phase hi⟩,?_⟩
  rintro ⟨hc,hm⟩ n
  rw [show T+n=T+n%l.length+l.length*(n/l.length) by
    have := Nat.div_add_mod n l.length;omega]
  exact (hc.iterate (Nat.le_add_right _ _) _).trans (hm _ (Nat.mod_lt _ hq))

theorem Occurs.mark (h : Occurs l) : true∈l := by
  obtain ⟨hq,v,T,_,hv⟩ := h
  obtain ⟨d,hd,ha⟩ := marked hv.cycle hq
  have he := hv.phase hd
  rw [List.getElem?_eq_getElem hd] at he
  have hh : l[d]=true := he.symm.trans ha
  exact hh ▸ List.getElem_mem hd

theorem stamp_time (hd : d<q) (T i : Nat) :
    ∃ k, first T d q i+stamp q d=T+q*k := by
  refine ⟨2*(q+i+budget q)+1,?_⟩
  unfold first launch stamp
  rw [Nat.mul_succ,←Nat.mul_assoc q 2,Nat.mul_comm q 2,Nat.mul_add,Nat.mul_add]
  unfold tick
  omega

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Pattern.cycle
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Pattern.phase
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Pattern.yaw
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.pattern_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Occurs.mark
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.stamp_time
