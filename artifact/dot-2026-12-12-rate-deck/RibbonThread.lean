import RibbonDeck

/-!
# Closing the pulse converse by finite directed inclusions

A chain of roster certificates need only end at the phase-95
stencil. It does not have to contain a recurrent mask or explicitly
record the entire trajectory of the observer.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
namespace Paint

open Deck

def empty : Deck := ⟨2,0,0,fun _ => ⟨0,0,0,0⟩,fun _ _ _ => 0,1⟩

def initial : Deck :=
  ⟨2,0,9,fun g => ⟨2*g+1,0,0,1⟩,fun _ _ _ => 0,1⟩

inductive Route : Bool → Bool → Deck → Nat → Prop where
  | terminal {z pos} {d : Deck} (h : d.Cleared z pos 6 0 (stencil (!pos))) : Route z pos d 1
  | forward {z pos} {d e : Deck} {n} (h : d.Cleared z pos e.W e.H e.accepts)
      (next : Route (!z) (!pos) e n) : Route z pos d (n+1)
  | vacuous {z pos} {d : Deck} {n} (h : d.count=0) : Route z pos d n

variable {s : State} {j T k n : Nat} {z pos : Bool} {d : Deck}

theorem start (h : Arc s j true) : initial.EntryAt s j true := by
  obtain ⟨hl,hb,hp⟩ := h.range
  change depth s j true≤17 at hb
  change depth s j true%2=1 at hp
  refine ⟨(depth s j true).toNat/2,0,?_,?_,by change Nat.testBit 1 0=true;decide,?_⟩
  · change (depth s j true).toNat/2<9;omega
  · change depth s j true=(↑(2*((depth s j true).toNat/2)+1):Int);omega
  intro p u v hu hv hU hV
  change (u<2 → (run s j).board p=Nat.testBit 0 (atCell u v)) ∧
    (v<0 → (run s j).board p=Nat.testBit 0 (atCell v u))
  constructor
  · intro h';rw [Nat.zero_testBit]
    exact h.clear p (.inl (by omega))
  omega

private theorem stop_at {z pos : Bool} {d : Deck}
    (h : d.Cleared z pos 6 0 (stencil (!pos)))
    (ha : Arc s j z) (hs : (chart s j z).positive=pos) (hd : d.EntryAt s j z) :
    ∀ i<104, readColor s (j+duration z+i)=standardColor (95+i) := by
  obtain ⟨e,X,Y,he,hg,ht⟩ := h.forward ha hs hd
  have hp : (chart s (j+duration z) (!z)).positive= !pos := by
    rw [ha.transpose,Chart.next_positive (perpendicular _ _ _),hs]
  rw [←hp] at ht
  have hh := sealed_block (perpendicular _ _ _) rfl (begin_u _ _ _) he (end_blank ha) hg ht
  intro i hi
  rw [readColor,run_add s (j+duration z)]
  exact hh i hi

theorem Route.reads (h : Route z pos d n)
    (hw : ∀ i<8, Arc s (clock T i) (kind i)) (hk : k+n=8) (hz : kind k=z)
    (hs : (chart s (clock T k) z).positive=pos) (hd : d.EntryAt s (clock T k) z) :
    ∀ i<104, readColor s (T+416+i)=standardColor (95+i) := by
  induction h generalizing k with
  | @terminal z pos d h =>
    have h' := hw k (by omega)
    rw [hz] at h'
    have ht : clock T k+duration z=T+416 := by
      rw [←hz,←clock_step,show k+1=8 by omega,clock_eight]
    rw [←ht]
    exact stop_at h h' hs hd
  | @forward z pos d e n h _ ih =>
    have ha := hw k (by omega)
    rw [hz] at ha
    obtain ⟨D,X,Y,he,hg,ht⟩ := h.forward ha hs hd
    refine ih (k:=k+1) (by omega) (by rw [kind_step,hz]) ?_ ?_
    · rw [clock_step,hz,ha.transpose,Chart.next_positive (perpendicular _ _ _),hs]
    rw [clock_step,hz]
    exact enter he hg ht
  | vacuous h =>
    obtain ⟨g,_,hg,_⟩ := hd
    omega

theorem eight (neg : Route true false initial 8) (pos : Route true true initial 8) : Eight := by
  intro s T h
  have hd := start (s:=s) (j:=clock T 0) (h 0 (by decide))
  cases hs : (chart s (clock T 0) true).positive
  · exact neg.reads h (k:=0) rfl rfl hs hd
  exact pos.reads h (k:=0) rfl rfl hs hd

end Paint
end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.start
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Route.reads
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.eight
