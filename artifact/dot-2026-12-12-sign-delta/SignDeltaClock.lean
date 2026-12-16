import SignDeltaReturn

/-!
# Clock constraints on the translating suffix

A rise is strict in the absolute deadline D, not necessarily
in its relative delay L. The reset delays are always at least
two throughout the translating suffix.
-/

namespace LangtonsAnt.SignTrace.Delta
open Signature (Profile Certified)
open Shifts (relative)

variable {f : FiniteState} {r : Profile} {t : Nat}

theorem cycle (hr : Certified f r) (ht : r.u≤t) :
    deadline f r (t+r.p)=deadline f r t+r.p := by
  rw [deadline,deadline,Shifts.periodic hr ht]
  omega

theorem floor (hr : Certified f r) (ht : r.u≤t) : 2≤(relative f r t).L := by
  obtain ⟨_,ha,hp⟩ := Shifts.translated hr ht
  obtain ⟨_,ha',hp'⟩ := Shifts.translated hr (t:=t+1) (by omega)
  have h := align hr t
  by_cases he : (relative f r t).L=1
  · rw [deadline,he] at h
    have hh := (single h (align hr (t+1))).1
    rw [deadline] at hh
    omega
  omega

theorem rises (hr : Certified f r) (ht : r.u≤t)
    (he : (relative f r t).L≤(relative f r (t+1)).L) :
    readColor f.toState t=false ∧
      Final f.toState t (t+(relative f r (t+1)).L) ∧
      4≤(relative f r (t+1)).L ∧ (relative f r (t+1)).L%4=0 := by
  have hu : deadline f r t<deadline f r (t+1) := by unfold deadline;omega
  have hr' := rise (align hr t) (align hr (t+1)) hu
  have hq := residue (align hr t) (align hr (t+1)) (Nat.ne_of_lt hu)
  rw [Nat.max_eq_right (Nat.le_of_lt hu),deadline] at hq
  rw [deadline,show t+1+(relative f r (t+1)).L-1=t+(relative f r (t+1)).L by omega] at hr'
  have hmin := floor hr ht
  exact ⟨hr'.1,hr'.2,by omega,by omega⟩

theorem drops (hr : Certified f r)
    (he : (relative f r (t+1)).L+2≤(relative f r t).L) :
    readColor f.toState t=true ∧
      Final f.toState t (t+(relative f r t).L-1) ∧
      5≤(relative f r t).L ∧ (relative f r t).L%4=1 := by
  have hu : deadline f r (t+1)<deadline f r t := by unfold deadline;omega
  have hd := drop (align hr t) (align hr (t+1)) hu
  have hq := residue (align hr t) (align hr (t+1)) (Nat.ne_of_gt hu)
  rw [Nat.max_eq_left (Nat.le_of_lt hu),deadline] at hq
  exact ⟨hd.1,hd.2,by omega,by omega⟩

theorem flat (hr : Certified f r)
    (he : (relative f r t).L=(relative f r (t+1)).L+1) :
    ∀ j, t+(relative f r t).L≤j → ¬Same f.toState t j := by
  have hh : deadline f r t=deadline f r (t+1) := by unfold deadline;omega
  have eq := (flat_iff (align hr t) (align hr _)).mp hh
  rw [←hh,Nat.min_self] at eq
  exact eq

end LangtonsAnt.SignTrace.Delta
