import SignShiftPeriod

/-!
# A finite atlas of reset clocks for all shifts

There are u transient rows, followed by p cyclic rows. The cyclic
word may have a smaller period. Its first possible start cannot
move left of u because the physical countdown is still decreasing.
-/

namespace LangtonsAnt.SignTrace.Shifts
open Signature (Profile Certified)

def index (r : Profile) (t : Nat) : Nat :=
  if t<r.u then t else r.u+(t-r.u)%r.p

def atlas (f : FiniteState) (r : Profile) : List Profile :=
  (List.range (r.u+r.p)).map (relative f r)

def lookup (r : Profile) (table : List Profile) (t : Nat) :=
  table[index r t]?

variable {f : FiniteState} {r z : Profile} {t T Q : Nat}

theorem valid_index (hr : Certified f r) (t : Nat) : index r t<r.u+r.p := by
  rw [index]
  split
  · omega
  exact Nat.add_lt_add_left (Nat.mod_lt _ hr.clock.motion.pos) _

theorem repeated (hr : Certified f r) (ht : r.u≤t) (k : Nat) :
    relative f r (t+r.p*k)=relative f r t := by
  induction k with
  | zero => rw [Nat.mul_zero,Nat.add_zero]
  | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,periodic hr (by omega : r.u≤t+r.p*k),ih]

theorem reduce (hr : Certified f r) (t : Nat) :
    relative f r (index r t)=relative f r t := by
  rw [index]
  split
  · rfl
  have hh := repeated hr (Nat.le_add_right r.u ((t-r.u)%r.p)) ((t-r.u)/r.p)
  rw [Nat.add_assoc,Nat.mod_add_div,show r.u+(t-r.u)=t by omega] at hh
  exact hh.symm

theorem size (f : FiniteState) (r : Profile) : (atlas f r).length=r.u+r.p := by
  simp [atlas]

theorem row (hr : Certified f r) (t : Nat) :
    lookup r (atlas f r) t=some (relative f r t) := by
  rw [lookup,atlas,List.getElem?_map,List.getElem?_range (valid_index hr t)]
  exact congrArg some (reduce hr t)

theorem lookup_iff (hr : Certified f r) :
    lookup r (atlas f r) t=some z ↔ Certified (f.run t) z := by
  rw [row hr,Option.some.injEq]
  exact ⟨fun he => he ▸ reset hr t,fun hz => Signature.unique (reset hr t) hz⟩

theorem same_time (h : relative f r t=relative f r T) :
    t=T ∨ r.u≤t ∧ r.u≤T := by
  have hh : r.u-t=r.u-T := congrArg Profile.u h
  omega

theorem earliest (hr : Certified f r) :
    (∃ Q, 0<Q ∧ ∀ i, T≤i → relative f r (i+Q)=relative f r i) ↔ r.u≤T := by
  constructor
  · rintro ⟨Q,hq,hh⟩
    have := same_time (hh T (Nat.le_refl _))
    omega
  intro ht
  exact ⟨r.p,hr.clock.motion.pos,fun _ hi => periodic hr (by omega)⟩

end LangtonsAnt.SignTrace.Shifts
