import SignShiftLoad

/-!
# Exact trichotomy of all reset starts

The test compares the reset affine start with the reset physical
start, not with a canonical phase of the 104-letter word. It never
scans a new trajectory out to a possibly distant last contact.
-/

namespace LangtonsAnt.SignTrace.Shifts
open Signature (Profile Certified)

def outcome (f : FiniteState) (r : Profile) (t : Nat) : Ordering :=
  if r.u≤t then .gt
  else if load f r t=[] then
    if predecessor f r∈(f.run t).black then .lt else .eq
  else .gt

def earlier (f : FiniteState) (r : Profile) :=
  (List.range r.u).filter fun t => outcome f r t == .lt

def same (f : FiniteState) (r : Profile) :=
  (List.range r.u).filter fun t => outcome f r t == .eq

variable {f : FiniteState} {r : Profile} {t : Nat}

theorem transient (hr : Certified f r) (ht : t<r.u) :
    ((relative f r t).a<r.u-t ↔ load f r t=[] ∧ predecessor f r∈(f.run t).black) ∧
    ((relative f r t).a=r.u-t ↔ load f r t=[] ∧ predecessor f r∉(f.run t).black) ∧
    (r.u-t<(relative f r t).a ↔ load f r t≠[]) := by
  have h := Dormant.restricted (reset hr t).clock
  have hu : (relative f r t).u=r.u-t := rfl
  have he := empty_iff hr (t:=t) (by omega)
  have hm := equal_iff hr ht
  have hl : (relative f r t).a<r.u-t ↔ (relative f r t).L=r.u-t := by omega
  have hs : (relative f r t).a=r.u-t ↔
      (relative f r t).L≤r.u-t ∧ (relative f r t).L≠r.u-t := by omega
  have hg : r.u-t<(relative f r t).a ↔ ¬(relative f r t).L≤r.u-t := by omega
  rw [hl,hs,hg,←he,hm]
  simp [Ne,hm]
  exact fun hx => Or.inl hx

theorem translated (hr : Certified f r) (ht : r.u≤t) :
    (relative f r t).u=0 ∧ (relative f r t).a=(relative f r t).L ∧
      0<(relative f r t).a := by
  have h := Dormant.restricted (reset hr t).clock
  have hu : (relative f r t).u=r.u-t := rfl
  omega

theorem exact (hr : Certified f r) (t : Nat) :
    (outcome f r t=.lt ↔ (relative f r t).a<r.u-t) ∧
    (outcome f r t=.eq ↔ (relative f r t).a=r.u-t) ∧
    (outcome f r t=.gt ↔ r.u-t<(relative f r t).a) := by
  rw [outcome]
  by_cases ht : r.u≤t
  · have hh := translated hr ht
    rw [ite_eq_left ht]
    simp [Nat.sub_eq_zero_of_le ht,hh.2.2,Nat.ne_of_gt hh.2.2]
  obtain ⟨hl,he,hg⟩ := transient hr (t:=t) (by omega)
  rw [ite_eq_right ht,hl,he,hg]
  by_cases hf : load f r t=[]
  · by_cases hp : predecessor f r∈(f.run t).black <;> simp [hf,hp]
  simp [hf]

theorem earlier_iff (hr : Certified f r) :
    t∈earlier f r ↔ (relative f r t).a<(relative f r t).u := by
  rw [earlier,List.mem_filter,List.mem_range,beq_iff_eq,(exact hr t).1]
  change _ ↔ _<r.u-t
  omega

theorem same_iff (hr : Certified f r) :
    t∈same f r ↔ (relative f r t).a=(relative f r t).u := by
  rw [same,List.mem_filter,List.mem_range,beq_iff_eq,(exact hr t).2.1]
  change _ ↔ _=r.u-t
  by_cases ht : t<r.u
  · simp [ht]
  have := translated hr (t:=t) (by omega)
  omega

theorem cancel_iff (hr : Certified f r) :
    t∈earlier f r ↔ t<r.u ∧ load f r t=[] ∧ predecessor f r∈(f.run t).black := by
  rw [earlier_iff hr]
  change _<r.u-t ↔ _
  by_cases ht : t<r.u
  · rw [(transient hr ht).1,and_iff_right ht]
  omega

end LangtonsAnt.SignTrace.Shifts
