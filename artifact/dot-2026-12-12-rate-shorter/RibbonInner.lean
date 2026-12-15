import RibbonRobust

/-!
# Keeping the terminal pair without demanding its successor

Opening remembers just the first two arrivals on the active axis,
the signed transverse displacement and the exact local read bounds.
Twenty-five record bits suffice to extract it, with the preceding
four steps available, even if no further records are observed.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
open Entry

structure Opening (s : State) (j : Nat) (z : Bool) : Prop where
  first : Link s j (gap z)
  transverse : side (run s j).dir (run s j).pos (run s (j+gap z)).pos=1
  word : ∃ c : Bool, reads (run s j) (gap z+4)=prefixWord z c
  coast : reads (run s (j+gap z)) 4=suffix

def Twin (s : State) (a b : Int) (t : Nat) (z : Bool) : Prop :=
  ∀ i≤24, newColumn s a b (t+i)=true ↔ i=0 ∨ i=gap z

variable {s : State} {j t : Nat} {a b : Int} {z : Bool}

theorem Opening.unrotate {r : Direction} (h : Opening (rotateState r s) j z) :
    Opening s j z := by
  refine ⟨h.first.unrotate,?_,?_,?_⟩
  · have hr := h.transverse
    rw [run_add (rotateState r s) j (gap z)] at hr
    change (arrival (run (rotateState r s) j) (gap z)).2=1 at hr
    rw [rotate_run,arrival_rotate,arrival,←run_add] at hr
    exact hr
  · have hh := h.word
    rwa [rotate_run,reads_rotate] at hh
  have hh := h.coast
  rwa [rotate_run,reads_rotate] at hh

theorem Twin.pair (h : Twin s a b t z) (hw : 7≤width s a b t) :
    Pair s a b t (gap z) := by
  have hg : gap z=10 ∨ gap z=14 := by cases z <;> decide
  refine ⟨by omega,by omega,(h 0 (by decide)).mpr (by omega),
    (h (gap z) (by omega)).mpr (by omega),?_⟩
  intro i hi hk
  apply Bool.eq_false_iff.mpr
  rw [Ne,h i (by omega)]
  omega

theorem Twin.opening (h : Twin s a b t z) (hw : 7≤width s a b t)
    (hs : Supported s a b) (ht : 4≤t) : Opening s (t+1) z := by
  have hl := h.pair hw
  have hp : Pattern (run s (t+1)) (gap z) := by
    apply hl.pattern hs (by cases z <;> decide)
    intro i hi
    have hg : gap z≤14 := by cases z <;> decide
    apply Bool.eq_false_iff.mpr
    rw [Ne,show t+1+gap z+i=t+(1+gap z+i) by omega,h _ (by omega)]
    omega
  refine ⟨link hl hs,?_,?_,by rw [run_add s (t+1)];exact hp.2⟩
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

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Opening.unrotate
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Twin.pair
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Twin.opening
