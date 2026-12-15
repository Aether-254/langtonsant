import InkHull
import RadiusChoices

/-!
# Finite realizability of a supplied ultimately periodic read stream

The two lists are a transient u and one period w. The first bit
of w follows the last bit of u. An empty period is rejected.
No state, pose, radius, or promise of consistency is part of
the input. This decides a *specified* stream, not whether the
future of a given ant will eventually be periodic.
-/
namespace LangtonsAnt.Oblique.Clock.Lasso
open Ink Review

def emit (u w : List Bool) := delayed u.length w.length (u++w)

def Runs (u w : List Bool) (s : State) : Prop :=
  ∀ i, readColor s i=emit u w i

def Realizable (u w : List Bool) : Prop :=
  0<w.length ∧ ∃ s, FiniteSupport s.board ∧ Runs u w s

def budget (u w : List Bool) := (u.length+w.length)/2

def accept (u w : List Bool) : Bool :=
  decide (0<w.length) && possible (budget u w) u.length w.length (u++w)

variable {u w xs : List Bool} {s t : State} {P T R i : Nat}

theorem emit_eq (u w : List Bool) (i : Nat) :
    emit u w i=if i<u.length then u[i]?.getD false
      else w[(i-u.length)%w.length]?.getD false := by
  unfold emit delayed
  by_cases h : i<u.length
  · rw [ite_eq_left h,ite_eq_left h,List.getElem?_append_left h]
  · rw [ite_eq_right h,ite_eq_right h,
      List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]

theorem supplied (hi : i<(u++w).length) :
    (u++w)[i]?=some (emit u w i) := by
  have hb : i<u.length+w.length := by rwa [List.length_append] at hi
  unfold emit delayed
  split
  · rw [List.getElem?_eq_getElem hi];rfl
  next h =>
    rw [Nat.mod_eq_of_lt (by omega : i-u.length<w.length),
      Nat.add_sub_of_le (by omega),List.getElem?_eq_getElem hi]
    rfl

theorem Runs.shows (h : Runs u w s) : Shows s (u++w) :=
  fun _ hi => (supplied hi).trans (congrArg some (h _).symm)

theorem Runs.lag (h : Runs u w s) : Lag u.length w.length s := by
  apply reads_iff.mp
  intro i hi
  rw [h,h,emit_eq,emit_eq,ite_eq_right (by omega),ite_eq_right (by omega),
    show i+w.length-u.length=i-u.length+w.length by omega,Nat.add_mod_right]

theorem runs_iff (hp : 0<w.length) :
    Runs u w s ↔ Shows s (u++w) ∧ Lag u.length w.length s := by
  refine ⟨fun h => ⟨h.shows,h.lag⟩,?_⟩
  rintro ⟨hx,v,hh⟩ i
  have he := delayed_eq (xs:=u++w) hp hh
    (fun j hj => hx j (by rwa [List.length_append]))
  rw [emit,he]

/-- Restricting the support-radius cap further never loses a positive
completion, once it covers the first T+P query positions. -/
theorem capped (hp : 0<P) :
    Can R xs (Lag T P) ↔ Can (min R ((T+P)/2)) xs (Lag T P) := by
  constructor
  · rintro ⟨s,hs,hx,v,h⟩
    have he := clip hp h (finite_clear hp (finite_box hs))
    refine ⟨_,clipped_min hs _,hx.transport (fun i _ => he i),?_⟩
    apply reads_iff.mp
    intro i hi
    rw [←he,←he,h.reads_periodic hi]
  · rintro ⟨s,hs,hx,hg⟩
    refine ⟨s,?_,hx,hg⟩
    intro p h
    have := hs p h
    unfold Chord.Tripod.Near at *
    omega

theorem positive_iff (hp : 0<w.length) :
    Can (budget u w) (u++w) (Lag u.length w.length) ↔
      ∃ s, FiniteSupport s.board ∧ Runs u w s := by
  constructor
  · rintro ⟨s,hs,hx,hg⟩
    exact ⟨s,finite_box hs,(runs_iff hp).mpr ⟨hx,hg⟩⟩
  · rintro ⟨s,hs,hx⟩
    obtain ⟨v,hh⟩ := hx.lag
    have he := clip hp hh (finite_clear hp hs)
    have hg : Runs u w (clipped s (budget u w)) := fun i => (he i).symm.trans (hx i)
    exact ⟨_,clipped_local _ _,hg.shows,hg.lag⟩

theorem accept_iff : accept u w=true ↔ Realizable u w := by
  rw [accept,Bool.and_eq_true,decide_eq_true_eq,Realizable]
  apply and_congr_right
  intro hp
  exact (possible_iff hp (by simp : u.length+w.length≤(u++w).length)).trans (positive_iff hp)

/-- The witness may be taken in one fixed north-facing frame. -/
theorem normalized (h : Realizable u w) :
    ∃ s, s.pos=(0,0) ∧ s.dir=.north ∧ Local s (budget u w) ∧ Runs u w s := by
  obtain ⟨s,hs,hx,hg⟩ := (positive_iff h.1).mpr h.2
  obtain ⟨t,hm,ht,he⟩ := hs.place blank
  have hw := (runs_iff h.1).mpr ⟨hx,hg⟩
  exact ⟨t,hm.1.symm,hm.2.symm,ht,fun i => (he i).trans (hw i)⟩

def snapshot (s : State) (R : Nat) : FiniteState :=
  ⟨(square s.pos R).filter s.board,s.pos,s.dir⟩

theorem snapshot_eq (h : Local s R) : (snapshot s R).toState=s := by
  have hb : (snapshot s R).toState.board=s.board := by
    funext p
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hp
      have hx : p∈(snapshot s R).black := of_decide_eq_true hp
      exact (List.mem_filter.mp hx).2
    · intro hp
      have hx : p∈(snapshot s R).black :=
        List.mem_filter.mpr ⟨square_iff.mpr (h p hp),hp⟩
      exact decide_eq_true hx
  change State.mk (snapshot s R).toState.board s.pos s.dir=s
  rw [hb]

theorem accept_seed : accept u w=true ↔ 0<w.length ∧ ∃ f : FiniteState,
    f.pos=(0,0) ∧ f.dir=.north ∧ Local f.toState (budget u w) ∧ Runs u w f.toState := by
  rw [accept_iff]
  constructor
  · intro h
    obtain ⟨s,hs,hd,hb,hx⟩ := normalized h
    refine ⟨h.1,snapshot s (budget u w),hs,hd,?_,?_⟩ <;> rw [snapshot_eq hb] <;> assumption
  · rintro ⟨hp,f,_,_,_,h⟩
    exact ⟨hp,f.toState,f.finiteSupport,h⟩

#print axioms emit_eq
#print axioms runs_iff
#print axioms capped
#print axioms positive_iff
#print axioms accept_iff
#print axioms normalized
#print axioms snapshot_eq
#print axioms accept_seed

#eval accept [] []
#eval accept [true,false] [true]
#eval accept [] highwayWord
end LangtonsAnt.Oblique.Clock.Lasso
