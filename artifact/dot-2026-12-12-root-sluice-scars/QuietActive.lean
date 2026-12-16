import QuietScarGap

/-!
# From all covered prefixes to all finite seeds

For this existence argument only, discard initially black sites
which are never queried. This changes neither the trajectory nor
its reads, and leaves a seed covered by some finite prefix.
No computable cutoff for active initial ink is assumed.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Scars
open Pigment.Ledger (Covered)
open Pigment.Fuse (Same cylinder route)

def Permanent := ∀ s : State, FiniteSupport s.board → ∃ j, Scar s j

def Law := ∀ a, Bounded a

variable {s t : State} {a j : Nat}

theorem active (hs : FiniteSupport s.board) :
    ∃ (f : FiniteState) (a : Nat), f.black.Nodup ∧ Covered f a ∧
      (∀ i, (run f.toState i).pos=(run s i).pos) ∧
      (∀ i, readColor f.toState i=readColor s i) := by
  classical
  obtain ⟨g,hd,rfl⟩ := finiteSupport_representation s hs
  let xs := g.black.filter (fun p => decide (∃ i, (run g.toState i).pos=p))
  let f : FiniteState := ⟨xs,g.pos,g.dir⟩
  have hm (p : Point) :
      p∈xs ↔ p∈g.black ∧ ∃ i, (run g.toState i).pos=p := by
    simp [xs]
  have hx : f.toState.pos=g.toState.pos := rfl
  have hy : f.toState.dir=g.toState.dir := rfl
  have ht (n : Nat) : Same f.toState g.toState n := by
    apply (cylinder hx hy).mpr
    intro k _
    exact decide_eq_decide.mpr ((hm _).trans (and_iff_left ⟨k,rfl⟩))
  have hp (i : Nat) : (run f.toState i).pos=(run g.toState i).pos :=
    (route hx hy (ht i)).1
  have all : ∀ p∈xs, ∃ i, (run g.toState i).pos=p := fun p he => ((hm p).mp he).2
  obtain ⟨K,hk⟩ := uniform _ _ all
  refine ⟨f,K+1,hd.filter _,?_,hp,fun i => ht (i+1) i (Nat.lt_succ_self _)⟩
  intro p he
  obtain ⟨i,hi,hq⟩ := hk p he
  exact ⟨i,by omega,(hp i).trans hq⟩

theorem matched (hp : ∀ i, (run t i).pos=(run s i).pos)
    (hc : ∀ i, readColor t i=readColor s i) : Scar t j ↔ Scar s j := by
  simp only [Scar,hp,hc]

theorem global : Law ↔ Permanent := by
  constructor
  · intro h s hs
    obtain ⟨f,a,_,hf,hp,hc⟩ := active hs
    obtain ⟨j,hj⟩ := (bounded a).mp (h a) f hf
    exact ⟨j,(matched hp hc).mp hj⟩
  · intro h a
    exact (bounded a).mpr (fun f _ => h _ f.finiteSupport)

theorem stabilization : (∀ a, Stable a) ↔ Permanent := by
  rw [←global,Law]
  exact forall_congr' stable

theorem cofinal : (∀ A, ∃ a≥A, Bounded a) ↔ Permanent := by
  constructor
  · intro h
    apply global.mp
    intro A
    obtain ⟨a,ha,hb⟩ := h A
    apply (bounded A).mpr
    exact fun f hf => (bounded a).mp hb f (hf.mono ha)
  · exact fun h A => ⟨A,Nat.le_refl _,global.mpr h A⟩

end LangtonsAnt.BlackCountBound.Sluice.Scars
