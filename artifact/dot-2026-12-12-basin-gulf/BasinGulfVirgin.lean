import BasinGulfDrop

/-!
# Both exterior half-planes remain virgin through any fixed time

The margin d is measured from the anchor. The eastern cut is
x−d and the transverse cut after a true quarter turn is −a−d.
The latter is exactly the region of original signed height ≤a+d.
These are statements about the same chosen record and every state
in the requested finite prefix, including the prefix endpoint.
-/
namespace LangtonsAnt.Basin.Gulf
open Reed Grid Cone

def Virgin (s : State) (q : Bool) (x a : Int) (d T : Nat) :=
  ∀ i, i≤T →
    (run s i).pos.1<x-d ∧ Clear (run s i) (x-d) ∧
    a+d<sign q (run s i).pos.2 ∧ Clear (rotateState (Grid.roll q) (run s i)) (-a-d)

variable {s : State} {w T d : Nat} {q : Bool} {A x a X y : Int} {R : Int → Int → Prop}

theorem prefix_clear (hf : FiniteSupport s.board) (T : Nat) :
    ∃ B : Int, ∀ Z : Int, B≤Z → ∀ i, i≤T → (run s i).pos.1<Z ∧ Clear (run s i) Z := by
  obtain ⟨A,hs,hc⟩ := DiagonalStrip.fresh_east_cut hf
  refine ⟨A+T,?_⟩
  intro Z hz i hi
  have := prefix_bound s i
  refine ⟨by omega,?_⟩
  intro p hp
  cases h : (run s i).board p
  · rfl
  obtain ⟨j,hj,he⟩ := ink_witness (X:=p.1) (fun u hu => hc u (by omega)) hi
    (show (run s i).board (p.1,p.2)=true from h)
  have hh := prefix_bound s j
  rw [he] at hh
  dsimp only at hh
  omega

theorem Virgin.white (v : Virgin s q x a d T) (i : Nat) (hi : i≤T) (p : Point)
    (hp : x-d≤p.1 ∨ sign q p.2≤a+d) : (run s i).board p=false := by
  obtain ⟨_,hc,_,ht⟩ := v i hi
  rcases hp with h|h
  · exact hc p h
  have hh := ht (rotatePoint (Grid.roll q) p) (by rw [(turned _ q).1];omega)
  simpa only [rotateState,rotatePoint_inverse] using hh

theorem Virgin.move (v : Virgin s q x a d T) (hx : x≤X) (ha : y≤a) :
    Virgin s q X y d T := by
  intro i hi
  obtain ⟨hs,hc,hu,ht⟩ := v i hi
  exact ⟨by omega,fun p hp => hc p (by omega),by omega,fun p hp => ht p (by omega)⟩

theorem Sharp.virgin (h : Sharp s w q x a X y) (v : Virgin s q x a d T) :
    Virgin s q X y d T := by
  have := h.first.right
  have := h.gap
  exact v.move (by omega) (by omega)

theorem Samples.frontier (h : Samples s w q R) (hf : FiniteSupport s.board)
    (g : Gone s q) (A B k : Int) (d T : Nat) :
    ∃ x a X y, A≤x ∧ a≤B ∧ Sharp s w q x a X y ∧ R k (X+y) ∧
      Virgin s q x a d T ∧ Virgin s q X y d T := by
  obtain ⟨E,hE⟩ := prefix_clear hf T
  obtain ⟨S,hS⟩ := prefix_clear (finiteSupport_rotate hf (Grid.roll q)) T
  obtain ⟨C,hC⟩ := g.spatial (max (-B) (S+d))
  obtain ⟨x,a,X,y,hx,hb,hr⟩ := h (max A (max C (E+d))) k
  have := hC (by omega) hb.first.start
  have v : Virgin s q x a d T := by
    intro i hi
    obtain ⟨hs,hc⟩ := hE (x-d) (by omega) i hi
    obtain ⟨hu,ht⟩ := hS (-a-d) (by omega) i hi
    rw [rotate_run] at hu ht
    simp only [rotateState,(turned _ q).1] at hu
    exact ⟨hs,hc,by omega,ht⟩
  exact ⟨x,a,X,y,by omega,by omega,hb,hr,v,hb.virgin v⟩

end LangtonsAnt.Basin.Gulf
