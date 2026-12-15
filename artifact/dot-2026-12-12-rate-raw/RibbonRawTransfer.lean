import RibbonRawTip

/-!
# Unfiltered terminal transfer

The sink receives a depth and six 32-bit columns. Unlike produce,
project does not apply filterOut: no next-pair assumption is available.
The same gap-ten prefix at launch, hidden region, and scan are used.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw

variable {s : State} {a b c d : Int} {j i D m fuel : Nat} {l : Batch}
  {out : Finish} {sink : Nat → Nat → Bool}

theorem Tip.flight (h : Tip s a b c d j) (hz : l.a=false)
    (hp : (chart s j false).positive=l.pos) (hw : 2≤l.W ∧ l.W%2=0 ∧ l.H%2=0) :
    Flight (run s j) (chart s j false) l 57 := by
  refine ⟨perpendicular _ _ _,hp,hw,?_,?_⟩
  · intro i hi
    rw [←run_add]
    have hu := travel (run s j).dir (run s j) i
    rw [←run_add,stride,ite_eq_left rfl] at hu
    have hv := travel (chart s j false).e (run s (j+i)) (57-i)
    rw [←run_add,show j+i+(57-i)=j+57 by omega] at hv
    have ht : (chart s j false).v (run s (j+57)).pos= -1 := end_v s j false
    have hc : stride (chart s j false).e (run s (j+i)).dir (57-i) ≤ 29 := by
      unfold stride;split <;> omega
    refine ⟨h.ceiling (Nat.le_of_lt hi),?_,h.before hi,?_⟩
    · simp only [chart,Chart.u];unfold Reach at hu;omega
    unfold Chart.v at ht ⊢;unfold Reach at hv;omega
  rw [←run_add,hz]
  refine ⟨?_,end_v s j false,?_⟩
  · simp only [chart,duration,Bool.false_eq_true,ite_false]
  have ht := travel (run s j).dir (run s j) 57
  rw [←run_add,stride,ite_eq_left rfl] at ht
  simp only [chart,Chart.u,Bool.not_false,ite_true]
  unfold Reach at ht;omega

theorem Tip.replay (h : Tip s a b c d j) (hz : l.a=false)
    (hp : (chart s j false).positive=l.pos) (hw : 2≤l.W ∧ l.W%2=0 ∧ l.H%2=0)
    (hd : depth s j false=D)
    (hl : Lane (run s j) (chart s j false) l i 0 0) (hm : m.testBit i=true)
    (hit : plate l out D m=true) :
    Done (run s (j+57)) (chart s j false) l i out := by
  obtain ⟨q,hq⟩ := h.gate.word
  have ht := (Bool.and_eq_true_iff.mp hit).1
  have hlp : (prefixWord false false).length=14 := prefix_length _ _
  rw [run_add]
  apply spare (h.flight hz hp hw) (l:=prefixWord false false) (by omega)
  · rw [hlp];exact hq
  refine ⟨57,1,D,0,0,m,begin_u _ _ _,hd,hl,hm,Nat.le_refl _,?_⟩
  have hh : face (chart s j false) (run s j).dir=0 := by simp [face,chart]
  rw [hh,hlp]
  rw [runPlate,hz] at ht
  exact ht

def project (l : Batch) (fuel : Nat) (sink : Nat → Nat → Bool) : Finish :=
  fun e _ Y M => cover fuel M fun bit =>
    sink e (newX 6 (Nat.xor (Nat.div l.rows bit) Y))

def Exit (s : State) (j : Nat) (sink : Nat → Nat → Bool) : Prop :=
  ∃ e X : Nat, (chart s j false).u (run s (j+57)).pos=e ∧
    agrees (run s (j+57)) (chart s j false).next 6 0 X 0 ∧ sink e X=true

theorem Tip.transfer (h : Tip s a b c d j) (hs : InkRectangle s a b c d)
    (hz : l.a=false) (hp : (chart s j false).positive=l.pos)
    (hw : 2≤l.W ∧ l.W%2=0 ∧ l.H%2=0) (hc : 4≤l.H) (hd : depth s j false=D)
    (hl : Lane (run s j) (chart s j false) l i 0 0) (hm : m.testBit i=true)
    (hit : plate l (project l fuel sink) D m=true) :
    Exit s j sink := by
  obtain ⟨e,X,Y,M,hu,he,hm',ht⟩ := h.replay hz hp hw hd hl hm hit
  have ha := he.same.transpose (h.blank hs) (W:=6) (H:=0) (by omega) (Nat.zero_le _)
  have hd := cover_sound ht hm'
  refine ⟨e,newX 6 ((l.rows >>> i) ^^^ Y),hu,?_,?_⟩
  · simpa only [newY,high,Nat.land_eq,Nat.and_zero] using ha
  rw [Nat.shiftRight_eq_div_pow]
  exact hd

def test (L : Deck) (pos : Bool) (sink : Nat → Nat → Bool) (g : Nat) : Bool :=
  let l := L.batch false pos g
  plate l (project l L.fuel sink) (L.get g).D (L.get g).active

structure Audited (L : Deck) (pos : Bool) (sink : Nat → Nat → Bool) : Prop where
  shape : 2≤L.W ∧ L.W%2=0 ∧ L.H%2=0
  columns : 4≤L.H
  all : ∀ g<L.count, test L pos sink g=true

theorem Audited.advance {L : Deck} {pos : Bool} (hx : Audited L pos sink)
    (h : Tip s a b c d j) (hs : InkRectangle s a b c d)
    (hp : (chart s j false).positive=pos) (hd : L.EntryAt s j false) :
    Exit s j sink := by
  obtain ⟨g,i,hg,he,hm,hp'⟩ := hd
  exact h.transfer (l:=L.batch false pos g) hs rfl hp hx.shape hx.columns he
    (i:=i) (Lane.of_agrees hp') hm (hx.all g hg)

end LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.Tip.flight
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.Tip.replay
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.Tip.transfer
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.Audited.advance
