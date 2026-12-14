import PigmentStripe

/-!
# A duplicate-insensitive, black-only eastern coordinate probe

A positive result is exactly the doubled incoming-edge midpoint
coordinate when it is at least 2(R+1). The test only tries columns
represented in the supplied list; no work is proportional to a gap
between coordinates.
-/
namespace LangtonsAnt.Pigment
open Palette BoardTrace
set_option maxHeartbeats 0

variable {s t : FiniteState} {R n : Nat} {X : Int}

def probeAt (R : Nat) (vals : Int → Int) (p : Point) : Bool :=
  decide ((R:Int)<p.1 ∧ 0<vals p.1 ∧ vals (p.1+1)=0)

def probe (R : Nat) (xs : List Point) : Option Int :=
  let ps := insertAll xs []
  let vals := fun X => fold4 (-raw X ps)
  match ps.find? (probeAt R vals) with
  | none => none
  | some p => some (2*p.1-1+vals p.1)

theorem probe_eq (rel : run s.toState n=t.toState) (old : radius s≤R) :
    probe R t.black =
      if 2*((R:Int)+1)≤(middle t.toState).1 then some (middle t.toState).1 else none := by
  let m := (middle t.toState).1
  change (match (insertAll t.black []).find? (probeAt R (fun X => level X t.black)) with
      | none => none
      | some p => some (2*p.1-1+level p.1 t.black))=
    if 2*((R:Int)+1)≤m then some m else none
  have eq (X : Int) (h : (R:Int)<X) : level X t.black=clip m X := level_eq rel old h
  cases hit : (insertAll t.black []).find? (probeAt R (fun X => level X t.black)) with
  | none =>
    by_cases large : 2*((R:Int)+1)≤m
    · have ex : 0<level (m/2) t.black := by
        rw [eq _ (by omega)]
        unfold clip remainder
        omega
      obtain ⟨p,hp,hx⟩ := level_present ex
      apply False.elim
      apply List.find?_eq_none.mp hit p (mem_insertAll.mpr (Or.inl hp))
      apply decide_eq_true
      change (R:Int)<p.1 ∧ 0<level p.1 t.black ∧ level (p.1+1) t.black=0
      rw [hx,eq (m/2+1) (by omega)]
      unfold clip remainder
      omega
    rw [ite_eq_right large]
  | some p =>
    have h := List.find?_some hit
    unfold probeAt at h
    obtain ⟨hr,ha,hb⟩ := of_decide_eq_true h
    change 0<level p.1 t.black at ha
    change level (p.1+1) t.black=0 at hb
    rw [eq _ hr] at ha
    rw [eq _ (by omega)] at hb
    unfold clip remainder at ha hb
    rw [ite_eq_left (by omega)]
    change some (2*p.1-1+level p.1 t.black)=some m
    rw [eq _ hr]
    unfold clip remainder
    congr 1
    omega

#print axioms probe_eq
end LangtonsAnt.Pigment
