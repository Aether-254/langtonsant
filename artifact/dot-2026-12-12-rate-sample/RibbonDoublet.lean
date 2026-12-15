import RibbonMotion
import RibbonMemo

/-!
# A bounded observation on a single axis

Two successive records and the first record of the next block
supply the full Window hypotheses. Only 105 consecutive bits of
one axis are needed. Its previous width can be as low as 44 or 46,
according to the type of pair; the first record pays one unit.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
open Entry

def floorSize (z : Bool) : Nat := if z then 44 else 46

def Doublet (s : State) (a b : Int) (t : Nat) (z : Bool) : Prop :=
  ∀ i≤104, newColumn s a b (t+i)=true ↔ i=0 ∨ i=gap z ∨ i=104

variable {s : State} {a b : Int} {t j : Nat} {z : Bool}

theorem Window.unrotate {r : Direction} (h : Window (rotateState r s) j z) : Window s j z := by
  refine ⟨h.first.unrotate,h.follow.unrotate,?_,?_⟩
  · have hr := h.transverse
    rw [run_add (rotateState r s) j (gap z)] at hr
    change (arrival (run (rotateState r s) j) (gap z)).2=1 at hr
    rw [rotate_run,arrival_rotate,arrival,←run_add] at hr
    exact hr
  have hh := h.word
  rwa [rotate_run,reads_rotate] at hh

theorem Doublet.pairs (h : Doublet s a b t z) (hw : floorSize z≤width s a b t) :
    Pair s a b t (gap z) ∧ Pair s a b (t+gap z) (104-gap z) := by
  have hg : 10≤gap z ∧ gap z≤14 := by cases z <;> decide
  have hs : (104-gap z+1)/2≤floorSize z+1 ∧ 44≤floorSize z := by cases z <;> decide
  have hl : newColumn s a b t=true := (h 0 (by decide)).mpr (by omega)
  have hr : newColumn s a b (t+gap z)=true := (h (gap z) (by omega)).mpr (by omega)
  have hu := width_mono s a b (i:=t+1) (j:=t+gap z) (by omega)
  rw [width_step,hl,ite_eq_left rfl] at hu
  refine ⟨⟨by omega, by omega,hl,hr,?_⟩,⟨by omega,by omega,hr,?_,?_⟩⟩
  · intro i hi hk
    apply Bool.eq_false_iff.mpr
    rw [Ne,h i (by omega)]
    omega
  · rw [Nat.add_assoc,h _ (by omega)]
    omega
  intro i hi hk
  apply Bool.eq_false_iff.mpr
  rw [Ne,Nat.add_assoc,h _ (by omega)]
  omega

theorem Doublet.pattern (h : Doublet s a b t z) (hw : floorSize z≤width s a b t)
    (hs : Supported s a b) : Pattern (run s (t+1)) (gap z) := by
  apply (h.pairs hw).1.pattern hs (by cases z <;> decide)
  intro i hi
  have hg : gap z≤14 := by cases z <;> decide
  apply Bool.eq_false_iff.mpr
  rw [Ne,show t+1+gap z+i=t+(1+gap z+i) by omega,h _ (by omega)]
  omega

theorem Doublet.window (h : Doublet s a b t z) (hw : floorSize z≤width s a b t)
    (hs : Supported s a b) (ht : 4≤t) : Window s (t+1) z := by
  obtain ⟨hl,hr⟩ := h.pairs hw
  have hp := h.pattern hw hs
  refine ⟨link hl hs,?_,?_,?_⟩
  · rw [show t+1+gap z=t+gap z+1 by omega]
    exact link hr hs
  · rw [run_add s (t+1) (gap z)]
    cases z
    · have hh := hp.ten.1
      rw [arrival,Prod.mk.injEq] at hh
      exact hh.2
    exact hp.fourteen.1
  cases z
  · exact ⟨false,hp.ten.2⟩
  have hh := hl.backward hs hp (r:=t-4) (by omega)
  rw [show t+1=t-4+5 by omega,run_add s (t-4) 5] at hp
  have hm := hh.long_window hp
  rw [show 19=18+1 from rfl,reads_cons,long,List.cons.injEq,
    ←run_succ,←run_add s (t-4) (4+1),show t-4+(4+1)=t+1 by omega] at hm
  exact ⟨readColor (run s (t-4)) 4,hm.2⟩

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Window.unrotate
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Doublet.pairs
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Doublet.pattern
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Doublet.window
