import LassoReview
import PortalGrowth

/-!
# Construct a finite witness without expanding a long repeated tape

Normalize the initial frame. There is a single query for each
transient index, and a ray of queries for each phase of the period.
Given a cell, each phase contributes at most one hit, found by
integer division. The earliest hit prescribes the initial color.
-/
namespace LangtonsAnt.Oblique.Clock.Lasso
open Ink Review Chord Chord.Tripod

structure Source (u w : List Bool) (s : State) : Prop where
  period : 0<w.length
  origin : s.pos=(0,0)
  north : s.dir=.north
  tape : Runs u w s

def velocity (u w : List Bool) := Growth.drift u.length w.length (u++w)
def radius (u w : List Bool) := Growth.radius u.length w.length (u++w)

def phases (u w : List Bool) :=
  (List.range (u.length+w.length)).map fun i => (i,wordPos (emit u w) i)

def slot (T P : Nat) (v p : Point) (iq : Nat × Point) : Option Nat :=
  let k := if iq.1<T then 0 else Footprint.count v iq.2 p
  if Footprint.ray v iq.2 k=p then some (iq.1+P*k) else none

def visits (u w : List Bool) (p : Point) : List Nat :=
  (phases u w).filterMap (slot u.length w.length (velocity u w) p)

def paint (b : Nat → Bool) (ns : List Nat) : Bool :=
  match ns.min? with
  | some n => b n
  | none => false

def seed (u w : List Bool) : FiniteState :=
  let T := u.length
  let P := w.length
  let v := velocity u w
  let phases' := phases u w
  let marks := (square (0,0) (radius u w)).filter fun p =>
    paint (emit u w) (phases'.filterMap (slot T P v p))
  ⟨marks,(0,0),.north⟩

variable {u w : List Bool} {s : State} {p q v : Point} {T P i k n : Nat}

private theorem distance (hv : v≠(0,0)) (he : p=Footprint.ray v q k) :
    Footprint.count v q p=k := by
  have ha : p=Footprint.ray v q (Footprint.count v q p) :=
    of_decide_eq_true (Footprint.onRay_iff.mpr ⟨k,he⟩)
  have hm := ha.symm.trans he
  simp only [Footprint.ray,Prod.mk.injEq] at hm
  by_cases hx : v.1=0
  · have hy : v.2≠0 := fun e => hv (Prod.ext hx e)
    have := Int.eq_of_mul_eq_mul_right hy (Int.add_left_cancel hm.2)
    omega
  · have := Int.eq_of_mul_eq_mul_right hx (Int.add_left_cancel hm.1)
    omega

theorem slot_iff (hv : v≠(0,0)) :
    slot T P v p (i,q)=some n ↔
      ∃ k, (i<T → k=0) ∧ p=Footprint.ray v q k ∧ n=i+P*k := by
  simp only [slot]
  constructor
  · let k := if i<T then 0 else Footprint.count v q p
    by_cases h : Footprint.ray v q k=p
    · rw [ite_eq_left h]
      intro hn
      exact ⟨k,fun e => ite_eq_left e,h.symm,(Option.some.inj hn).symm⟩
    · rw [ite_eq_right h];intro h₀;contradiction
  · rintro ⟨k,hk,he,rfl⟩
    have hl : (if i<T then 0 else Footprint.count v q p)=k := by
      split
      next h => exact (hk h).symm
      next => exact distance hv he
    rw [hl,ite_eq_left he.symm]

theorem Source.point (h : Source u w s) (i : Nat) :
    (run s i).pos=wordPos (emit u w) i := by
  rw [(frame_position s i).1,h.origin,h.north,
    show readColor s=emit u w from funext h.tape]
  simp [addPoint,rotatePoint]

theorem Source.highway (h : Source u w s) :
    HighwayFrom s u.length w.length (velocity u w) := by
  obtain ⟨v,hv⟩ := h.tape.lag
  have he := Growth.observed_drift (xs:=u++w) h.period hv
    (fun j hj => h.tape.shows j (by rwa [List.length_append]))
  rw [h.north] at he
  change velocity u w=v at he
  rw [he]
  exact hv

theorem Source.nonzero (h : Source u w s) : velocity u w≠(0,0) :=
  h.highway.drift_ne_zero h.period

theorem Source.base (h : Source u w s) :
    Growth.Base s u.length w.length (radius u w) :=
  Growth.observed_base (xs:=u++w) h.period h.highway
    (fun j hj => h.tape.shows j (by rwa [List.length_append]))

theorem Source.visits (h : Source u w s) :
    n∈Lasso.visits u w p ↔ (run s n).pos=p := by
  simp only [Lasso.visits,List.mem_filterMap,phases,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨_,⟨j,hj,rfl⟩,he⟩
    rw [slot_iff h.nonzero,←h.point] at he
    obtain ⟨k,hk,ha,rfl⟩ := he
    by_cases hl : j<u.length
    · rw [hk hl,Footprint.zero] at ha
      rw [hk hl,Nat.mul_zero,Nat.add_zero,ha]
    · exact ((repeat_shift h.highway k j (by omega)).1).trans ha.symm
  · intro he
    by_cases hn : n<u.length
    · refine ⟨_,⟨n,by omega,rfl⟩,?_⟩
      rw [slot_iff h.nonzero,←h.point]
      exact ⟨0,fun _ => rfl,by rw [Footprint.zero,he],by omega⟩
    let i := u.length+(n-u.length)%w.length
    let k := (n-u.length)/w.length
    have hi : i<u.length+w.length := by
      unfold i
      have := Nat.mod_lt (n-u.length) h.period
      omega
    have hs : u.length≤i := by unfold i;omega
    have hk : i+w.length*k=n := by
      unfold i k
      rw [Nat.add_assoc,Nat.mod_add_div,Nat.add_sub_of_le (by omega)]
    refine ⟨_,⟨i,hi,rfl⟩,?_⟩
    rw [slot_iff h.nonzero,←h.point]
    have hu := (repeat_shift h.highway k i hs).1
    rw [hk,he] at hu
    exact ⟨k,by omega,hu,hk.symm⟩

theorem Source.color (h : Source u w s) :
    paint (emit u w) (Lasso.visits u w p)=true ↔ (∃ i, (run s i).pos=p) ∧ s.board p=true := by
  by_cases hd : ∃ i, (run s i).pos=p
  · obtain ⟨i,hi,hf⟩ := exists_first_nat _ hd
    have hm : (Lasso.visits u w p).min?=some i := by
      apply List.min?_eq_some_iff.mpr
      refine ⟨h.visits.mpr hi,?_⟩
      intro j hj
      exact Nat.le_of_not_lt fun hl => hf j hl (h.visits.mp hj)
    have he : Ink.First s i := fun j hj he => hf j hj (he.trans hi)
    simp only [paint,hm]
    rw [←h.tape i,he.ink,hi,and_iff_right hd]
  · have hm : Lasso.visits u w p=[] := by
      cases he : Lasso.visits u w p with
      | nil => rfl
      | cons i rest =>
        have hmem : i∈Lasso.visits u w p := by rw [he];simp
        exact (hd ⟨i,h.visits.mp hmem⟩).elim
    simp [paint,hm,hd]

#print axioms slot_iff
#print axioms Source.point
#print axioms Source.highway
#print axioms Source.base
#print axioms Source.visits
#print axioms Source.color
end LangtonsAnt.Oblique.Clock.Lasso

/-!
# Exact support, synthesis and direct certification

The finite witness contains exactly the initially black sites ever
queried by a compatible realization in this frame. We validate a
candidate by replaying only the supplied bits and checking the
resulting translated footprint, not a radius-sized repetition.
-/
namespace LangtonsAnt.Oblique.Clock.Lasso
open Ink Review Chord Chord.Tripod

def verify (u w : List Bool) : Bool :=
  let f := seed u w
  decide (0<w.length) && checkTrace f (u++w) &&
    Footprint.check f u.length w.length (velocity u w)

def synthesize (u w : List Bool) : Option FiniteState :=
  if verify u w then some (seed u w) else none

variable {u w xs : List Bool} {s : State} {f : FiniteState} {p : Point}

theorem square_distinct (o : Point) (B : Nat) : (square o B).Nodup := by
  unfold square List.Nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp
    intro j k hj he
    have := (Prod.mk.inj he).2
    omega
  · apply List.pairwise_lt_range.imp
    intro i j hij a ha b hb
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hb
    intro he
    have := (Prod.mk.inj he).1
    omega

theorem unique_marks (u w : List Bool) : (seed u w).black.Nodup :=
  (square_distinct (0,0) (radius u w)).filter _

theorem Source.marks (h : Source u w s) (hf : FiniteWord s) :
    p∈(seed u w).black ↔ (∃ i, (run s i).pos=p) ∧ s.board p=true := by
  change p∈(square (0,0) (radius u w)).filter
    (fun p => paint (emit u w) (Lasso.visits u w p)) ↔ _
  rw [List.mem_filter,square_iff,h.color]
  refine ⟨And.right,fun hd => ⟨?_,hd⟩⟩
  rw [←h.origin]
  exact (sandwich h.period h.highway (hf.clear h.period) hd.2 hd.1).near h.base

theorem Source.copy (h : Source u w s) (hf : FiniteWord s) :
    ∀ i, readColor s i=readColor (seed u w).toState i := by
  have hm : Footprint.Match s (seed u w).toState := ⟨h.origin,h.north⟩
  intro i
  have he : Same s (seed u w).toState (i+1) := by
    apply (Clock.same_iff hm).mpr
    intro j _
    apply Bool.eq_iff_iff.mpr
    change s.board (run s j).pos=true ↔ decide ((run s j).pos∈(seed u w).black)=true
    rw [decide_eq_true_eq,h.marks hf]
    exact ⟨fun e => ⟨⟨j,rfl⟩,e⟩,And.right⟩
  exact he i (by omega)

theorem build (h : Realizable u w) : Source u w (seed u w).toState := by
  obtain ⟨s,ho,hd,hb,hr⟩ := normalized h
  have hs : Source u w s := ⟨h.1,ho,hd,hr⟩
  have hf : FiniteWord s := ⟨s,finite_box hb,fun _ => rfl⟩
  exact ⟨h.1,rfl,rfl,fun i => (hs.copy hf i).symm.trans (hr i)⟩

theorem plays : checkTrace f xs=true ↔ Shows f.toState xs := by
  induction xs generalizing f with
  | nil => exact ⟨fun _ i h => (Nat.not_lt_zero i h).elim,fun _ => rfl⟩
  | cons b bs ih =>
    rw [checkTrace,Bool.and_eq_true,beq_iff_eq,ih,FiniteState.toState_step,shows_cons]
    rfl

theorem verify_iff : verify u w=true ↔ Realizable u w := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq,plays]
  constructor
  · rintro ⟨⟨hp,hx⟩,he⟩
    exact ⟨hp,_,(seed u w).finiteSupport,
      (runs_iff hp).mpr ⟨hx,_,(Footprint.check_iff hp).mp he⟩⟩
  · intro h
    have hs := build h
    exact ⟨⟨h.1,hs.tape.shows⟩,(Footprint.check_iff h.1).mpr hs.highway⟩

theorem verify_eq : verify u w=accept u w := by
  apply Bool.eq_iff_iff.mpr
  rw [verify_iff,accept_iff]

theorem some_iff : synthesize u w=some f ↔ Realizable u w ∧ f=seed u w := by
  unfold synthesize
  split
  next h => simp [verify_iff.mp h,eq_comm]
  next h => simp [mt verify_iff.mpr h]

theorem none_iff : synthesize u w=none ↔ ¬Realizable u w := by
  unfold synthesize
  split
  next h => simp [verify_iff.mp h]
  next h => simp [mt verify_iff.mpr h]

theorem produces (h : synthesize u w=some f) :
    f.black.Nodup ∧ f.pos=(0,0) ∧ f.dir=.north ∧
    Local f.toState (budget u w) ∧ Runs u w f.toState := by
  obtain ⟨hr,rfl⟩ := some_iff.mp h
  have hs := build hr
  refine ⟨unique_marks u w,rfl,rfl,?_,hs.tape⟩
  intro p hp
  have hm : p∈(seed u w).black := of_decide_eq_true hp
  have hf : FiniteWord (seed u w).toState :=
    ⟨_,(seed u w).finiteSupport,fun _ => rfl⟩
  have ha := (hs.marks hf).mp hm
  exact (active hr.1 hs.highway (seed u w).finiteSupport ha.2 ha.1).radius

#print axioms unique_marks
#print axioms Source.marks
#print axioms Source.copy
#print axioms build
#print axioms plays
#print axioms verify_iff
#print axioms verify_eq
#print axioms some_iff
#print axioms none_iff
#print axioms produces

#eval verify [] []
#eval verify [true,false] [true]
#eval (synthesize [] highwayWord).map fun f => f.black
#eval (synthesize (highwayWord.take 3) (highwayWord.drop 3++highwayWord.take 3)).map
  fun f => f.black.length
end LangtonsAnt.Oblique.Clock.Lasso
