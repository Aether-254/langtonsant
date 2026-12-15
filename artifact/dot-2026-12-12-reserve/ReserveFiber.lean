import StrataDensity

/-!
# The fiber of a complete read stream at a fixed starting pose

Relative to any representative with all of its initial ink exposed,
the same stream is obtained by adding precisely an arbitrary finite
set of sites outside the entire path.
-/
namespace LangtonsAnt.Pigment.Reserve
open Strata Ledger Fuse
set_option maxHeartbeats 0
variable {f g : FiniteState} {s t : State} {p : Point} {n k : Nat}

def Unseen (s : State) (p : Point) := ∀ i, (run s i).pos≠p

def Room (s : State) (k : Nat) :=
  ∃ ps : List Point, ps.Nodup ∧ ps.length=k ∧ ∀ p∈ps, Unseen s p

def Infinite (s : State) :=
  ∀ xs : List Point, ∃ p, p∉xs ∧ Unseen s p

theorem agrees (a : g.pos=f.pos) (b : g.dir=f.dir) :
    trace g=trace f ↔
      ∀ i, (run f.toState i).pos∈g.black ↔ (run f.toState i).pos∈f.black := by
  constructor
  · intro w i
    have h : Same g.toState f.toState (i+1) := fun j _ => congrFun w j
    have e := (cylinder (s:=g.toState) (t:=f.toState) a b).mp h i (Nat.lt_succ_self _)
    exact ⟨fun m => of_decide_eq_true (e.symm.trans (decide_eq_true m)),
      fun m => of_decide_eq_true (e.trans (decide_eq_true m))⟩
  intro w
  funext i
  suffices h : Same g.toState f.toState (i+1) from h i (Nat.lt_succ_self _)
  apply (cylinder (s:=g.toState) (t:=f.toState) a b).mpr
  intro j _
  apply Bool.eq_iff_iff.mpr
  simp only [FiniteState.toState,decide_eq_true_eq]
  exact w j

theorem fiber (a : g.pos=f.pos) (b : g.dir=f.dir) (v : Covered f n) :
    trace g=trace f ↔
      f.black ⊆ g.black ∧ ∀ p∈g.black, p∉f.black → Unseen f.toState p := by
  rw [agrees a b]
  constructor
  · intro r
    constructor
    · intro p h
      obtain ⟨i,_,e⟩ := v p h
      rw [←e] at h ⊢
      exact (r i).mpr h
    intro p m w i e
    rw [←e] at m w
    exact w ((r i).mp m)
  rintro ⟨u,r⟩ i
  exact ⟨fun h => Classical.byContradiction (fun w => r _ h w i rfl),fun h => u h⟩

theorem same_path (a : g.pos=f.pos) (b : g.dir=f.dir) (r : trace g=trace f) (i : Nat) :
    (run g.toState i).pos=(run f.toState i).pos :=
  (route (s:=g.toState) (t:=f.toState) (n:=i) a b (fun j _ => congrFun r j)).1

theorem excludes (v : Covered f n) (p : Point) (h : p∈f.black) :
    ¬Unseen f.toState p := by
  obtain ⟨i,_,e⟩ := v p h
  exact fun g => g i e

theorem different {ps : List Point} (v : Covered f n) (d : f.black.Nodup)
    (u : ps.Nodup) (m : ∀ p∈ps, Unseen f.toState p) : (f.black++ps).Nodup :=
  List.nodup_append.mpr ⟨d,u,fun p h q g e => excludes v p h (e.symm ▸ m q g)⟩

#print axioms agrees
#print axioms fiber
#print axioms same_path
#print axioms different
end LangtonsAnt.Pigment.Reserve
