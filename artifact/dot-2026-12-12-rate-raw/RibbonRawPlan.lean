import RibbonRawBranches

/-!
# From the seven existing advances and one unfiltered check to the 452-tick trigger

A path consumes n ordinary advances before its final B landing.
These hypotheses are not discharged here. Offsets refer to departures:
positions through t+452 suffice and there is no observation at t+452.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

open Paint Paint.Raw

inductive Plan : Bool → Bool → Deck → Nat → Prop where
  | terminal {L : Deck} (h : Audited L false candidate) : Plan false false L 0
  | forward {z pos} {L E : Deck} {n} (h : L.Cleared z pos E.W E.H E.accepts)
      (next : Plan (!z) (!pos) E n) : Plan z pos L (n+1)
  | vacuous {z pos} {L : Deck} {n} (h : L.count=0) : Plan z pos L n

def Plans := Plan true false initial 7 ∧ Plan true true initial 7

structure EndPanel (s : State) (a b c d : Int) (t : Nat) : Prop where
  base : BasePanel s a b c d t
  ten : record s a b c d (t+426)=false
  thirtyFive : record s a b c d (t+451)=false

variable {s : State} {a b c d : Int} {t k n : Nat} {z pos : Bool} {L : Deck}

theorem Plan.exits (h : Plan z pos L n)
    (hw : ∀ i<7, ThinArc s (clock (t+1) i) (kind i))
    (ha : Tip s a b c d (t+360)) (hi : InkRectangle s a b c d)
    (hk : k+n=7) (hz : kind k=z)
    (hs : (chart s (clock (t+1) k) z).positive=pos)
    (hd : L.EntryAt s (clock (t+1) k) z) :
    (chart s (t+360) false).positive=false ∧ Exit s (t+360) candidate := by
  induction h generalizing k with
  | terminal h =>
    rw [show k=7 by omega] at hs hd
    exact ⟨hs,h.advance ha hi hs hd⟩
  | @forward z pos L E n h _ ih =>
    have hu := hw k (by omega)
    rw [hz] at hu
    obtain ⟨D,X,Y,he,hg,ht⟩ := h.advance hu hs hd
    refine ih (k:=k+1) (by omega) (by rw [kind_step,hz]) ?_ ?_
    · rw [clock_step,hz,hu.transpose,Chart.next_positive (perpendicular _ _ _),hs]
    rw [clock_step,hz]
    exact Deck.enter he hg ht
  | vacuous h =>
    obtain ⟨g,_,hg,_⟩ := hd
    omega

theorem BasePanel.branch (h : BasePanel s a b c d t) (proof : Plans)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) :
    Portal (view (run s (t+417))) ∨ record s a b c d (t+426)=true ∨
      record s a b c d (t+451)=true := by
  have ha : Bridge s (clock (t+1) 0) true := h.bridge hs hw (by decide)
  have hd := start (show Arc s (clock (t+1) 0) true from
    ⟨ha,ha.first_depth,by rw [←ha.next_depth];exact ha.second_depth⟩)
  have hh := h.thin hs hw
  have ht := tip h hs hw
  suffices (chart s (t+360) false).positive=false ∧ Exit s (t+360) candidate from
    ht.branch hs this.1 this.2
  cases he : (chart s (clock (t+1) 0) true).positive
  · exact proof.1.exits hh ht hs (k:=0) rfl rfl he hd
  exact proof.2.exits hh ht hs (k:=0) rfl rfl he hd

theorem EndPanel.portal (h : EndPanel s a b c d t) (proof : Plans)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) :
    Portal (view (run s (t+417))) := by
  rcases h.base.branch proof hs hw with hp|he|he
  · exact hp
  · rw [h.ten] at he;contradiction
  rw [h.thirtyFive] at he;contradiction

theorem EndPanel.physical (h : EndPanel s a b c d t) (proof : Plans)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) :
    let v := drift (run s (t+417)).dir
    HighwayFrom s (t+417) 104 v ∧ StandardHighwayFrom s (t+426) v := by
  obtain ⟨ha,hb⟩ := (h.portal proof hs hw).physical
  refine ⟨?_,hb.of_run⟩
  intro n hn
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hh := ha r (Nat.zero_le _)
  rw [←run_add,←run_add,Nat.add_assoc (t+417) r 104 |>.symm] at hh
  exact hh

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Plan.exits
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.BasePanel.branch
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.EndPanel.portal
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.EndPanel.physical
