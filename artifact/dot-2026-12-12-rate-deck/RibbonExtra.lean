import RibbonProject

/-!
# A spare call for exhaustion of a clock

Outside an actual arc the search may use its very last step and
still fail to reach v=−1. The extra structural call allows that
failure to be pruned by the clock test. It never lengthens a
physical arc or adds an allowed arrival.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
namespace Paint

def runPlate (b : Batch) (out : Finish) (D m : Nat) (c : Bool) : Bool :=
  let n := duration b.a
  insist b (scan b out (n-(gap b.a+4)+1)) (prefixWord b.a c) n 1 D 0 0 0 m

def plate (b : Batch) (out : Finish) (D m : Nat) : Bool :=
  runPlate b out D m false && (!b.a || runPlate b out D m true)

variable {b : Batch} {f : Chart} {s : State} {i n j m W H : Nat} {out : Finish}

theorem Ready.spare {l : List Bool} (h : Flight s f b n) (hn : l.length<n)
    (hw : Entry.reads s l.length=l)
    (ha : Ready s f b i n (insist b (scan b out (n-l.length+1)) l)) :
    Done (run s n) f b i out := by
  have hh : n-l.length+l.length=n := by omega
  have h' : Flight s f b (n-l.length+l.length) := hh.symm ▸ h
  have ha' : Ready s f b i (n-l.length+l.length) (insist b (scan b out (n-l.length+1)) l) :=
    by rw [hh];exact ha
  have ht := ha'.insisted (by omega) h' hw
  have hv := ht.scans (h.drop (by omega)) (by omega) (Nat.le_succ _)
  rwa [←run_add,show l.length+(n-l.length)=n by omega] at hv

private theorem follows_extra (h : Arc s j b.a) (hs : (chart s j b.a).positive=b.pos)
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
  apply Ready.spare (of_arc h hs hw) hn (by rw [prefix_length];exact hc)
  refine ⟨duration b.a,1,D,0,0,m,begin_u _ _ _,hd,hl,hm,Nat.le_refl _,?_⟩
  have hh : face (chart s j b.a) (run s j).dir=0 := by
    simp [face,chart]
  rw [hh,prefix_length]
  exact ht

private theorem guarded_extra (h : Arc s j b.a) (hs : (chart s j b.a).positive=b.pos)
    (hw : 2≤b.W ∧ b.W%2=0 ∧ b.H%2=0) {D : Nat} (hd : depth s j b.a=D)
    (hl : Lane (run s j) (chart s j b.a) b i 0 0) (hm : m.testBit i=true)
    (hit : plate b (filterOut b out) D m=true) :
    Done (run s (j+duration b.a)) (chart s j b.a) b i out := by
  obtain ⟨e,x,y,M,hu,hl',hm',hto⟩ := follows_extra h hs hw hd hl hm hit
  obtain ⟨c,hc⟩ := h.right.word
  have hh := hl'.passes_ok hm' (perpendicular _ _ _) hs rfl hu (end_v _ _ _) h.stop hc
  rw [filterOut,live hh,Bool.false_or] at hto
  exact ⟨e,x,y,_,hu,hl',hh,hto⟩

theorem transfer_extra (h : Arc s j b.a) (hs : (chart s j b.a).positive=b.pos)
    (hw : 2≤b.W ∧ b.W%2=0 ∧ b.H%2=0) {D : Nat} (hd : depth s j b.a=D)
    (hl : Lane (run s j) (chart s j b.a) b i 0 0) (hm : m.testBit i=true)
    {fuel : Nat} {g : Sink} (hW : W≤b.H+2) (hH : H≤b.W)
    (hit : plate b (produce b W H fuel g) D m=true) :
    ∃ e X Y : Nat, depth s (j+duration b.a) (!b.a)=e ∧
      agrees (run s (j+duration b.a)) (chart s (j+duration b.a) (!b.a)) W H X Y ∧
      g e X Y=true := by
  obtain ⟨e,X,Y,M,hu,hs',hm',hc⟩ := guarded_extra h hs hw hd hl hm hit
  have hz := cover_sound hc hm'
  rw [h.next_depth]
  refine ⟨e,newX W ((b.rows >>> i) ^^^ Y),newY H ((b.cols >>> i) ^^^ X),hu,?_,?_⟩
  · have hb := end_blank h
    rw [h.transpose] at hb ⊢
    exact hs'.same.transpose hb hW hH
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
  exact hz

end Paint
end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Ready.spare
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.transfer_extra
