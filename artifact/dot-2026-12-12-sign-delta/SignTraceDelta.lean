import SignDeltaClock

/-!
# Nonconstant deadline variation on each translating cycle

Some relative delay strictly increases, i.e. an absolute jump
of at least two. There is also a relative decrease, which can
be an absolute plateau rather than an absolute drop.
-/

namespace LangtonsAnt.SignTrace.Delta
open Signature (Profile Certified)
open Shifts (relative)

variable {f : FiniteState} {r : Profile} {t : Nat}

theorem black (hr : Certified f r) (ht : r.u≤t) :
    ∃ j, t≤j ∧ j<t+r.p ∧ readColor f.toState j=true := by
  apply Classical.byContradiction
  intro hn
  have hm := hr.clock.motion
  have hs := Onset.physical hm
  have all (i : Nat) (hi : t≤i) : readColor f.toState i=false := by
    let j := t+(i-t)%r.p
    have hj : t≤j := Nat.le_add_right _ _
    have hl : j<t+r.p := Nat.add_lt_add_left (Nat.mod_lt _ hm.pos) _
    have he := multiples (Onset.base hs) (show r.u≤j by omega) ((i-t)/r.p)
    have heq : j+(i-t)/r.p*r.p=i := by
      unfold j
      rw [Nat.mul_comm _ r.p,Nat.add_assoc,Nat.mod_add_div]
      omega
    rw [heq] at he
    rw [he]
    exact Bool.eq_false_iff.mpr (fun hb => hn ⟨j,hj,hl,hb⟩)
  have hr' : Repeats (readColor f.toState) t 1 := by
    intro i hi
    rw [all i hi,all _ (by omega)]
  have hl := Nat.le_of_dvd (by decide : 0<1) (Onset.least hs hr' (by decide)).2
  have hh := Signature.status hr
  omega

theorem fall (hr : Certified f r) (ht : r.u≤t) :
    ∃ j, t≤j ∧ j<t+r.p ∧ (relative f r (j+1)).L<(relative f r j).L := by
  obtain ⟨j,hj,hl,hb⟩ := black hr ht
  refine ⟨j,hj,hl,Nat.lt_of_not_le ?_⟩
  intro he
  rw [(rises hr (by omega : r.u≤j) he).1] at hb
  contradiction

theorem jump (hr : Certified f r) (ht : r.u≤t) :
    ∃ j, t≤j ∧ j<t+r.p ∧ deadline f r j+2≤deadline f r (j+1) := by
  apply Classical.byContradiction
  intro hn
  have anti (i k : Nat) (hi : t≤i) (hik : i≤k) (hk : k≤t+r.p) :
      (relative f r k).L≤(relative f r i).L := by
    induction hik with
    | refl => exact Nat.le_refl _
    | @step j hj ih =>
      change i≤j at hj
      rw [Nat.succ_eq_add_one]
      have he : ¬deadline f r j+2≤deadline f r (j+1) :=
        fun he => hn ⟨_,by omega,by omega,he⟩
      unfold deadline at he
      have := ih (by omega)
      omega
  obtain ⟨j,hj,hk,he⟩ := fall hr ht
  have left := anti t j (by omega) hj (by omega)
  have right := anti (j+1) (t+r.p) (by omega) (by omega) (by omega)
  rw [Shifts.periodic hr ht] at right
  omega

end LangtonsAnt.SignTrace.Delta
