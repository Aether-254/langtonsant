import RibbonShorter

/-!
# The existing plate checks also certify thin arcs

The physical flight uses the left-hand ceiling and the right-hand
past. The filter needs only the right-hand prefix; it does not need
any record after that prefix. No definition of a numerical checker
or roster has been changed.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Paint

variable {s : State} {z : Bool} {b : Batch} {out : Finish} {i j W H m : Nat}

theorem of_thin (h : ThinArc s j b.a) (hs : (chart s j b.a).positive=b.pos)
    (hw : 2≤b.W ∧ b.W%2=0 ∧ b.H%2=0) :
    Flight (run s j) (chart s j b.a) b (duration b.a) := by
  refine ⟨perpendicular _ _ _,hs,hw,?_,?_⟩
  · intro a ha;rw [←run_add]
    have hu := h.ceiling (Nat.le_of_lt ha)
    have hx := h.small_u (Nat.le_of_lt ha)
    have hy := h.before ha
    have hv := travel (chart s j b.a).e (run s (j+a)) (duration b.a-a)
    rw [←run_add,show j+a+(duration b.a-a)=j+duration b.a by omega] at hv
    have ht := end_v s j b.a
    have hb : duration b.a≤57 := by cases b.a <;> decide
    have hc : stride (chart s j b.a).e (run s (j+a)).dir (duration b.a-a) ≤ 29 := by
      unfold stride;split <;> omega
    refine ⟨by split at hu <;> omega,by omega,hy,?_⟩
    unfold Chart.v at ht ⊢;unfold Reach at hv;omega
  rw [←run_add]
  exact ⟨rfl,end_v _ _ _,h.stop⟩

theorem thin_beyond (h : ThinArc s j z) (hi : i≤duration z)
    {p : Point} (hp : (chart s j z).u p<0) : (run s (j+i)).board p=false := by
  induction i with
  | zero => exact h.clear p (.inl (by omega))
  | succ i ih =>
    have ht := h.ceiling (i:=i) (by omega)
    have he : p≠(run s (j+i)).pos := by intro he;rw [he] at hp;split at ht <;> omega
    rw [←Nat.add_assoc,run_succ]
    change flip _ _ _=_
    rw [flip_other _ he];exact ih (by omega)

theorem thin_blank (h : ThinArc s j z) :
    Blank (run s (j+duration z)) (chart s (j+duration z) (!z)) := by
  intro p hp
  rcases hp with hu|hv
  · apply h.right.first.clear _ (Nat.le_refl _) p
    simp only [chart,Chart.u] at hu;omega
  rw [h.transpose,Chart.next_uv _ _ |>.2] at hv
  exact thin_beyond h (Nat.le_refl _) hv

private theorem follows_thin (h : ThinArc s j b.a) (hs : (chart s j b.a).positive=b.pos)
    (hw : 2≤b.W ∧ b.W%2=0 ∧ b.H%2=0) {D : Nat} (hd : depth s j b.a=D)
    (hl : Lane (run s j) (chart s j b.a) b i 0 0) (hm : m.testBit i=true)
    (hit : plate b out D m=true) :
    Done (run s (j+duration b.a)) (chart s j b.a) b i out := by
  obtain ⟨c,hc⟩ := h.left.word
  have ht : runPlate b out D m c=true := by
    rw [plate,Bool.and_eq_true] at hit
    cases c
    · exact hit.1
    cases he : b.a
    · have hp : prefixWord b.a true=prefixWord b.a false := by
        simp only [prefixWord,he,Bool.false_eq_true,ite_false]
      rw [runPlate,hp];exact hit.1
    exact Bool.or_eq_true_iff.mp hit.2 |>.resolve_left (by rw [he];decide)
  have hn : (prefixWord b.a c).length<duration b.a := by
    rw [prefix_length];cases b.a <;> decide
  rw [run_add]
  apply Ready.spare (of_thin h hs hw) hn (by rw [prefix_length];exact hc)
  refine ⟨duration b.a,1,D,0,0,m,begin_u _ _ _,hd,hl,hm,Nat.le_refl _,?_⟩
  have hh : face (chart s j b.a) (run s j).dir=0 := by
    simp [face,chart]
  rw [hh,prefix_length]
  exact ht

private theorem guarded_thin (h : ThinArc s j b.a) (hs : (chart s j b.a).positive=b.pos)
    (hw : 2≤b.W ∧ b.W%2=0 ∧ b.H%2=0) {D : Nat} (hd : depth s j b.a=D)
    (hl : Lane (run s j) (chart s j b.a) b i 0 0) (hm : m.testBit i=true)
    (hit : plate b (filterOut b out) D m=true) :
    Done (run s (j+duration b.a)) (chart s j b.a) b i out := by
  obtain ⟨e,x,y,M,hu,hl',hm',hto⟩ := follows_thin h hs hw hd hl hm hit
  obtain ⟨c,hc⟩ := h.right.word
  have hh := hl'.passes_ok hm' (perpendicular _ _ _) hs rfl hu (end_v _ _ _) h.stop hc
  rw [filterOut,live hh,Bool.false_or] at hto
  exact ⟨e,x,y,_,hu,hl',hh,hto⟩

theorem transfer_thin (h : ThinArc s j b.a) (hs : (chart s j b.a).positive=b.pos)
    (hw : 2≤b.W ∧ b.W%2=0 ∧ b.H%2=0) {D : Nat} (hd : depth s j b.a=D)
    (hl : Lane (run s j) (chart s j b.a) b i 0 0) (hm : m.testBit i=true)
    {fuel : Nat} {g : Sink} (hW : W≤b.H+2) (hH : H≤b.W)
    (hit : plate b (produce b W H fuel g) D m=true) :
    ∃ e X Y : Nat, depth s (j+duration b.a) (!b.a)=e ∧
      agrees (run s (j+duration b.a)) (chart s (j+duration b.a) (!b.a)) W H X Y ∧
      g e X Y=true := by
  obtain ⟨e,X,Y,M,hu,hs',hm',hc⟩ := guarded_thin h hs hw hd hl hm hit
  have hz := cover_sound hc hm'
  rw [h.next_depth]
  refine ⟨e,newX W ((b.rows >>> i) ^^^ Y),newY H ((b.cols >>> i) ^^^ X),hu,?_,?_⟩
  · have hb := thin_blank h
    rw [h.transpose] at hb ⊢
    exact hs'.same.transpose hb hW hH
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
  exact hz

namespace Deck
variable {d : Deck} {pos : Bool} {sink : Sink}

theorem Cleared.advance (h : d.Cleared z pos W H sink)
    (ha : ThinArc s j z) (hs : (chart s j z).positive=pos) (hd : d.EntryAt s j z) :
    ∃ e X Y : Nat, depth s (j+duration z) (!z)=e ∧
      agrees (run s (j+duration z)) (chart s (j+duration z) (!z)) W H X Y ∧
      sink e X Y=true := by
  obtain ⟨g,i,hg,he,hm,hp⟩ := hd
  exact transfer_thin (b:=d.batch z pos g) (i:=i) ha hs h.shape he
    (Lane.of_agrees hp) hm h.cols h.rows (h.all g hg)

end Deck
end LangtonsAnt.FinitePassage.Span.Ribbon.Paint

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.of_thin
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.thin_beyond
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.thin_blank
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.transfer_thin
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Deck.Cleared.advance
