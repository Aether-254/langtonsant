import TraceParity

/-!
# One eventual record side on each active axis of a translating trajectory
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit

open Fit

structure Locked (s : State) (z : Box) (U P : Nat) : Prop where
  positive : 0<P
  clock : ∀ t≥U, bit s z (t+P)=bit s z t
  same : ∀ i≥U, ∀ j≥U, bit s z i=true → bit s z j=true →
    (side s i).horizontal=(side s j).horizontal → side s i=side s j

variable {s : State} {v : Point} {z : Box} {U P T i j : Nat}

theorem shift (hh : HighwayFrom s T P v) (hi : T≤i) :
    side s (i+P)=side s i ∧ entry s (i+P)=entry s i+wall (Grid.point v) (side s i) := by
  obtain ⟨hp,hd⟩ := hh (i+1) (by omega)
  have hs : side s (i+P)=side s i := by
    unfold side
    rw [show i+P+1=i+1+P by omega,hd]
  refine ⟨hs,?_⟩
  unfold entry
  rw [hs,show i+P+1=i+1+P by omega,hp]
  cases side s i <;> dsimp only [Grid.point,wall] <;> omega

theorem forward (hh : HighwayFrom s T P v) (hP : 0<P)
    (hi : T≤i) (hb : bit s z i=true) (he : bit s z (i+P)=bit s z i) :
    0<wall (Grid.point v) (side s i) := by
  obtain ⟨hd,hx⟩ := shift hh hi
  have ht := (ordered hb (he.trans hb) hd.symm).mpr (by omega)
  omega

private theorem same_direction (v : Point) (a b : Direction)
    (ha : 0<wall (Grid.point v) a) (hb : 0<wall (Grid.point v) b)
    (he : a.horizontal=b.horizontal) : a=b := by
  cases a <;> cases b <;>
    simp [Direction.horizontal,Grid.point,wall] at ha hb he ⊢ <;> omega

theorem lock (h : PeriodicTail s) (z : Box) : ∃ U P, Locked s z U P := by
  obtain ⟨T,P,v,hp,hh⟩ := h
  obtain ⟨u,hu,he,_⟩ := event_schedule hh z.a z.b z.c z.d
  refine ⟨u,P,hp,he,?_⟩
  intro i hi j hj h₁ h₂
  exact same_direction v _ _ (forward hh hp (by omega) h₁ (he i hi))
    (forward hh hp (by omega) h₂ (he j hj))

theorem Locked.mul (h : Locked s z U P) (hi : U≤i) (k : Nat) :
    bit s z (i+P*k)=bit s z i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,h.clock _ (by omega),ih]

end LangtonsAnt.FinitePassage.Span.History.TraceLimit

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.shift
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.forward
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.lock
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Locked.mul
