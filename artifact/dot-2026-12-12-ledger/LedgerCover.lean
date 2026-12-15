import LedgerClock

/-!
# Exhausting a known black count reconstructs the initial state

Before time n means among the reads at times 0,…,n−1. The starting
pose is needed only for literal equality of states. With just a
read prefix one recovers the state up to rotation and translation.
-/
namespace LangtonsAnt.Pigment.Ledger
open Fuse
set_option maxHeartbeats 0
variable {f g : FiniteState} {n m C : Nat} {x : Point}

def Seen (f : FiniteState) (n : Nat) (x : Point) :=
  ∃ k<n, (run f.toState k).pos=x

def Covered (f : FiniteState) (n : Nat) :=
  ∀ x∈f.black, Seen f n x

def Exhausted (f : FiniteState) (C n : Nat) :=
  f.black.length=C ∧ Covered f n

theorem Seen.mono (h : Seen f n x) (u : n≤m) : Seen f m x := by
  obtain ⟨k,l,a⟩ := h
  exact ⟨k,by omega,a⟩

theorem Covered.mono (h : Covered f n) (u : n≤m) : Covered f m :=
  fun p a => (h p a).mono u

theorem Covered.fixed (h : Covered f n) (d : f.black.Nodup)
    (u : g.black.length≤f.black.length) (x : g.pos=f.pos) (a : g.dir=f.dir)
    (w : Same g.toState f.toState n) : g.toState=f.toState := by
  have sub : f.black ⊆ g.black := by
    intro p m
    obtain ⟨k,l,e⟩ := h p m
    have b := (cylinder (s:=g.toState) (t:=f.toState) x a).mp w k l
    rw [e] at b
    exact of_decide_eq_true (b.trans (decide_eq_true m))
  have back : g.black ⊆ f.black := by
    intro p m
    apply Classical.byContradiction
    intro away
    have fresh := List.nodup_cons.mpr ⟨away,d⟩
    have inside : p::f.black ⊆ g.black := by
      intro q v
      rcases List.mem_cons.mp v with rfl|t
      · exact m
      exact sub t
    have lim := fresh.length_le_of_subset inside
    rw [List.length_cons] at lim
    omega
  have color : g.toState.board=f.toState.board := by
    funext p
    exact decide_eq_decide.mpr (show p∈g.black ↔ p∈f.black from ⟨fun v => back v,fun v => sub v⟩)
  change State.mk g.toState.board g.pos g.dir=State.mk f.toState.board f.pos f.dir
  rw [color,x,a]

theorem Covered.recover (h : Covered f n) (d : f.black.Nodup)
    (u : g.black.length≤f.black.length) (w : Same g.toState f.toState n) :
    ∃ r v, translate v (rotateState r g.toState)=f.toState := by
  obtain ⟨r,v,x,a⟩ := align g.toState f.toState
  let z := (g.rotate r).translate v
  have e : z.toState=translate v (rotateState r g.toState) := by
    rw [←FiniteState.toState_rotate,←FiniteState.toState_translate]
  refine ⟨r,v,e.symm.trans (h.fixed d ?_ ?_ ?_ ?_)⟩
  · simpa only [z,FiniteState.translate,FiniteState.rotate,List.length_map] using u
  · exact (congrArg State.pos e).trans x
  · exact (congrArg State.dir e).trans a
  intro k l
  rw [e,translate_readColor,rotate_readColor]
  exact w k l

theorem Covered.forecast (h : Covered f n) (d : f.black.Nodup)
    (u : g.black.length≤f.black.length) (w : Same g.toState f.toState n) :
    EqualReads g.toState f.toState := by
  obtain ⟨r,v,e⟩ := h.recover d u w
  intro k
  rw [←e,translate_readColor,rotate_readColor]

#print axioms Covered.fixed
#print axioms Covered.recover
#print axioms Covered.forecast
end LangtonsAnt.Pigment.Ledger
