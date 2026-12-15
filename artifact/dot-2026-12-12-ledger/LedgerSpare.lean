import LedgerCover

/-!
# A delayed mark defeats every finite positive test with slack

At any start, follow its own trajectory past the prefix pinning all
positive extensions. A fresh later query outside the old support exists
by escape from finite sets. Inserting a mark there preserves the
prefix but changes the stream, so the result must be negative.
The same insertion after erasing an unseen mark preserves exact count.
-/
namespace LangtonsAnt.Pigment.Ledger
open Fuse
set_option maxHeartbeats 0
variable {f g a : FiniteState} {n C : Nat} {Q : State → Prop}

structure Match (f g : FiniteState) (n : Nat) : Prop where
  pos : g.pos=f.pos
  dir : g.dir=f.dir
  reads : Same g.toState f.toState n

theorem Match.trans (h : Match f g n) (j : Match g a n) : Match f a n :=
  ⟨j.pos.trans h.pos,j.dir.trans h.dir,fun k l => (j.reads k l).trans (h.reads k l)⟩

theorem Match.pose (h : Match f g n) {k : Nat} (l : k≤n) :
    (run g.toState k).pos=(run f.toState k).pos ∧
    (run g.toState k).dir=(run f.toState k).dir := by
  obtain ⟨x,r,_⟩ := route h.pos h.dir (shorten h.reads l)
  exact ⟨x,r⟩

theorem insert (pin : Pinned Q) (d : f.black.Nodup) (n : Nat) :
    ∃ p, p∉f.black ∧ ∃ g : FiniteState, g.black=p::f.black ∧
      g.black.Nodup ∧ Match f g n ∧ ¬EqualReads g.toState f.toState ∧ ¬Q g.toState := by
  obtain ⟨m,b⟩ := pin f.toState
  let past := (List.range (n+m)).map fun j => (run f.toState j).pos
  obtain ⟨k,out⟩ := escapes_finite_set f.toState (f.black++past)
  let p := (run f.toState k).pos
  have free : p∉f.black := fun z => out (List.mem_append_left _ z)
  let g : FiniteState := ⟨p::f.black,f.pos,f.dir⟩
  have obs := cylinder (s:=g.toState) (t:=f.toState) (n:=n+m) rfl rfl
  have req : Same g.toState f.toState (n+m) := by
    apply obs.mpr
    intro j l
    have neq : (run f.toState j).pos≠p := fun e =>
      out (List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_range.mpr l,e⟩))
    change decide (_∈p::f.black)=decide (_∈f.black)
    simp [neq]
  have changed : ¬EqualReads g.toState f.toState := by
    intro h
    have y := (cylinder (s:=g.toState) (t:=f.toState) (n:=k+1) rfl rfl).mp
      (fun j _ => h j) k (by omega)
    change decide (p∈p::f.black)=decide (p∈f.black) at y
    simp [free] at y
  exact ⟨p,free,g,rfl,List.nodup_cons.mpr ⟨free,d⟩,⟨rfl,rfl,shorten req (by omega)⟩,
    changed,fun q => changed (b _ (shorten req (by omega)) q)⟩

theorem erase (d : f.black.Nodup) (miss : ¬Covered f n) :
    ∃ p∈f.black, ¬Seen f n p ∧ ∃ g : FiniteState,
      g.black=f.black.erase p ∧ g.black.Nodup ∧ Match f g n := by
  obtain ⟨p,m,v⟩ : ∃ p∈f.black, ¬Seen f n p := by
    apply Classical.byContradiction
    intro no
    exact miss (fun p a => Classical.byContradiction (fun y => no ⟨p,a,y⟩))
  let g : FiniteState := ⟨f.black.erase p,f.pos,f.dir⟩
  refine ⟨p,m,v,g,rfl,d.erase p,rfl,rfl,?_⟩
  apply (cylinder (s:=g.toState) (t:=f.toState) rfl rfl).mpr
  intro j l
  have a : (run f.toState j).pos≠p := fun e => v ⟨j,l,e⟩
  exact decide_eq_decide.mpr (List.mem_erase_of_ne a)

#print axioms Match.pose
#print axioms insert
#print axioms erase
end LangtonsAnt.Pigment.Ledger
