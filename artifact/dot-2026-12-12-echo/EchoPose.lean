import EchoChoice
import EchoPad

/-!
# Revealing exact count, starting pose and all observed motion

For a read-invariant property whose positive realizations translate
at some clock, existential compatibility is unchanged on genuine tapes
when all of these extra observations are supplied.
-/
namespace LangtonsAnt.Pigment.Echo
open Ledger Fuse
set_option maxHeartbeats 0
variable {T P B C n : Nat} {f : FiniteState} {Q : State → Prop}

def Event (Q : State → Prop) :=
  ∀ f : FiniteState, Q f.toState → ∃ t p, 0<p ∧ Clock t p f.toState

theorem map_distinct (fn : Point → Point) (inj : ∀ a b, fn a=fn b → a=b)
    {ps : List Point} (h : ps.Nodup) : (ps.map fn).Nodup := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨no,d⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih d⟩
    intro m
    obtain ⟨x,a,b⟩ := List.mem_map.mp m
    exact no ((inj _ _ b) ▸ a)

theorem reset (g f : FiniteState) (d : g.black.Nodup) :
    ∃ z : FiniteState, z.black.Nodup ∧ z.black.length=g.black.length ∧
      z.pos=f.pos ∧ z.dir=f.dir ∧ EqualReads z.toState g.toState := by
  obtain ⟨r,v,x,a⟩ := align g.toState f.toState
  let z := (g.rotate r).translate v
  have b : z.toState=translate v (rotateState r g.toState) := by
    rw [←FiniteState.toState_rotate,←FiniteState.toState_translate]
  refine ⟨z,?_,?_,(congrArg State.pos b).trans x,(congrArg State.dir b).trans a,?_⟩
  · apply map_distinct (addPoint v) ?ax
    · apply map_distinct (rotatePoint r) ?ax' d
      intro p q y
      have e := congrArg (rotatePoint (inverseRotation r)) y
      simpa using e
    intro p q y
    simp only [addPoint,Prod.mk.injEq] at y
    apply Prod.ext <;> omega
  · simp only [z,FiniteState.translate,FiniteState.rotate,List.length_map]
  intro k
  rw [b,translate_readColor,rotate_readColor]

theorem precise (inv : Invariant Q) (event : Event Q) :
    Possible Q C (tape f.toState n) ↔ ∃ g : FiniteState, g.black.Nodup ∧
      g.black.length=C ∧ Match f g n ∧ Q g.toState := by
  rw [on_tape]
  constructor
  · rintro ⟨g,d,l,w,q⟩
    obtain ⟨_,_,p,h⟩ := event g q
    obtain ⟨a,b,u,_,_,e⟩ := fill d p h l
    obtain ⟨z,c,r,x,t,m⟩ := reset a f b
    have j : EqualReads z.toState g.toState := fun k => (m k).trans (e k)
    exact ⟨z,c,r.trans u,⟨x,t,fun k i => (j k).trans (w k i)⟩,inv j.symm q⟩
  rintro ⟨g,d,l,w,q⟩
  exact ⟨g,d,Nat.le_of_eq l,w.reads,q⟩

theorem clock_event (p : 0<P) : Event (Clock T P) :=
  fun _ h => ⟨T,P,p,h⟩

theorem family_event : Event (By T B) := by
  rintro g ⟨p,l,_,h⟩
  exact ⟨T,p,l,h⟩

#print axioms reset
#print axioms precise
#print axioms clock_event
#print axioms family_event
end LangtonsAnt.Pigment.Echo
