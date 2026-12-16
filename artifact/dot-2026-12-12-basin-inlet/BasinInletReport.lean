import BasinInletCases

/-!
# Two alternative local tests with stronger western hypotheses

One designated sign needs to reject both layouts. The other
only needs the deep western wall, where the remote pair is absent.
No numerical instance of either test is asserted here.
-/
namespace LangtonsAnt.Basin.Inlet
open Reed Gulf Grid Cone

def Block (w d : Nat) (q : Bool) : Prop :=
  ∀ {s : State} {x a X y : Int} {N : Nat}, Cap s w → Sharp s w q x a X y →
    Virgin s q x a d 0 → Skirt s q X y → (Near s q x X y ∨ Remote s w q x a X y) →
    X+d≤(run s N).pos.1 → False

def Dam (w d : Nat) (q : Bool) : Prop :=
  ∀ {s : State} {x a X y : Int} {N : Nat}, Cap s w → Sharp s w q x a X y →
    Virgin s q x a d 0 → Wall s q X y → Near s q x X y →
    X+d≤(run s N).pos.1 → False

variable {s : State} {w n d u v : Nat} {q : Bool}

theorem initial (e : Sample s w q n) (h : d≤n) : Virgin s q e.x e.a d 0 := by
  intro i hi
  obtain ⟨ha,hb,hc,hd⟩ := e.anchor i (by omega)
  exact ⟨by omega,fun p hp => hb p (by omega),by omega,fun p hp => hd p (by omega)⟩

theorem Block.dam (b : Block w d q) : Dam w d q :=
  fun h e hv u hn he => b h e hv u.skirt (.inl hn) he

theorem Dam.reject (b : Dam w d q) (hw : w≤11) : NoSink w q := by
  intro s hf h g a _
  obtain ⟨f,p⟩ := deep h hw hf g a
  let e := f d
  have u := (p d).1
  obtain ⟨N,hN⟩ := g (e.X+d)
  exact b h e.record (initial e (Nat.le_refl _)) u (u.near h hw e.record) (hN N (Nat.le_refl _)).1

theorem Block.reject (b : Block w d q) (hw : w≤11) : NoLedge w q := by
  intro s L hf h g _ low l
  obtain ⟨f,p⟩ := fixed h hw hf g low l
  let e := f (d+3)
  have u := (p (d+3)).1
  obtain ⟨N,hN⟩ := g (e.X+d)
  exact b h e.record (initial e (by omega)) u (layout h hw e (by omega) u)
    (hN N (Nat.le_refl _)).1

theorem classify (lo : 10≤w) (hi : w≤11) (full : Block w u q) (other : Dam w v (!q)) :
    Classifies w := by
  apply (classifies_iff lo hi q).mpr
  refine ⟨full.reject hi,?_⟩
  cases q
  · exact ⟨Dam.reject (Block.dam full) hi,other.reject hi⟩
  exact ⟨other.reject hi,Dam.reject (Block.dam full) hi⟩

end LangtonsAnt.Basin.Inlet
