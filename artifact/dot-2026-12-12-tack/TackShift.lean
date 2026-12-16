import TackSeries

/-!
# Conditional translating-tail consequence

The first-passage series is an actual infinite sequence from the
unedited orbit. A positive level shift does not by itself provide
the required Y monotonicity.
-/
namespace LangtonsAnt.Pigment.Tack
open Inlet Palette
open Cairn (Shift cutoff level_add height)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r : Direction} {v : Point}
  {T P : Nat} {time : Nat → Nat} {pos : Nat → Point}

theorem Series.translated (a : Series s r time pos) (h : Shift s T P v)
    (g : 0<Bight.level r v) (x : 0<X r v) : Frequent s := by
  intro K
  obtain ⟨i,l⟩ := a.later (K+cutoff s T P)
  have d := h.record g (by omega) (a.site i)
  have e := h.record g (by rw [level_add];omega) d
  let j := i+(Bight.level r v).toNat
  have w : Bight.level r (pos j)=Bight.level r (addPoint (addPoint (pos i) v) v) := by
    rw [level_add,level_add,a.level j,a.level i]
    unfold j;omega
  have q := (unique (a.site j) e w).2
  refine ⟨r,time i,pos i,time j,pos j,0,by omega,a.block (by unfold j;omega),?_⟩
  rw [q,(shifted ..).1,(shifted ..).1];omega

theorem Series.direct (a : Series f.toState r time pos) (h : Shift f.toState T P v)
    (g : 0<Bight.level r v) (x : 0<X r v) : Quay.Direct f 2 :=
  (a.translated h g x).direct

def Drop (s : State) (r : Direction) (K : Nat) :=
  ∃ t o u p, (K:Int)<Bight.level r o ∧ Record s t r o ∧ Record s u r p ∧
    Bight.level r p=Bight.level r o+2 ∧ Y r p<Y r o

theorem build (a : Cairn.Unbounded s r) (K : Nat) (c : ¬Drop s r K) :
    ∃ time pos, Series s r time pos := by
  let n := norm s.pos+K+1
  have w (i : Nat) : ∃ t o, Bight.level r o=height s r (n+i) ∧ Record s t r o :=
    a.record (n+i) (by unfold n;omega)
  let ts (i : Nat) := Classical.choose (w i)
  have w' (i : Nat) : ∃ o, Bight.level r o=height s r (n+i) ∧ Record s (ts i) r o :=
    Classical.choose_spec (w i)
  let ps (i : Nat) := Classical.choose (w' i)
  have b (i : Nat) : Bight.level r (ps i)=height s r (n+i) ∧ Record s (ts i) r (ps i) :=
    Classical.choose_spec (w' i)
  have d (i : Nat) : Bight.level r (ps (i+1))=Bight.level r (ps i)+2 := by
    rw [(b _).1,(b _).1]
    unfold height;omega
  refine ⟨ts,ps,fun i => (b i).2,d,?_⟩
  intro i
  apply Int.le_of_not_gt
  intro l
  have y := Cairn.phase s r
  apply c
  refine ⟨ts i,ps i,ts (i+1),ps (i+1),?_,(b _).2,(b _).2,d i,l⟩
  rw [(b i).1];unfold height n;omega

theorem drops (h : Shift f.toState T P v) (g : 0<Bight.level r v) (x : 0<X r v)
    (b : ¬Quay.Direct f 2) (K : Nat) : Drop f.toState r K := by
  apply Classical.byContradiction
  intro c
  obtain ⟨_,_,a⟩ := build (h.unbounded g) K c
  exact b (a.direct h g x)

#print axioms Series.translated
#print axioms Series.direct
#print axioms build
#print axioms drops
end LangtonsAnt.Pigment.Tack
