import FoldSeed
import TerminalMirror

/-!
# Meaning of the queue on full-plane runs

The unconsumed tickets are realized by a chain of completed launches.
Only the right half-plane is compared at the joins. The sum of their
actual durations records exactly how much of the period is still
waiting to be played on the right.
-/

namespace LangtonsAnt.FreshPieces.Fold

def Same (b c : Board) : Prop := ∀ p : Point, 0≤p.1 → b p=c p

def ahead (v : Point) (b : Board) : Board := fun p => b (addPoint p v)

structure Trip (s : State) (y z : Int) (r : Nat) : Prop where
  start : s.pos=(0,y)
  dir : s.dir=.east
  inside : ∀ j, j<r → 0≤(run s j).pos.1
  stop : (run s r).pos=(-1,z)
  back : (run s r).dir=.west

inductive Chain : Board → Board → List Ticket → Nat → Prop
  | nil {b c} (same : Same b c) : Chain b c [] 0
  | cons {b c s y z r q k} (same : Same b s.board) (trip : Trip s y z r)
      (rest : Chain (run s r).board c q k) : Chain b c ((y,z)::q) (r+k)

variable {b c d : Board} {s u : State} {v : Point} {k r t n : Nat}
  {q : List Ticket} {y z : Int}

theorem Same.trans (h : Same b c) (h' : Same c d) : Same b d :=
  fun p hp => (h p hp).trans (h' p hp)

theorem Chain.replace (h : Chain b c q k) (hd : Same d b) : Chain d c q k := by
  cases h with
  | nil h => exact .nil (hd.trans h)
  | cons hs ht hr => exact .cons (hd.trans hs) ht hr

theorem Chain.append (h : Chain b s.board q k) (ht : Trip s y z r) :
    Chain b (run s r).board (q++[(y,z)]) (k+r) := by
  generalize he : s.board=c at h
  induction h with
  | nil hs =>
    rw [←he] at hs
    rw [Nat.zero_add]
    exact .cons hs ht (.nil (fun _ _ => rfl))
  | cons hs hp _ ih =>
    rw [Nat.add_assoc]
    exact .cons hs hp (ih he)

theorem mirror_prefix (hm : Mirrors 0 v s u)
    (hx : ∀ j, j<n → 0≤(run s j).pos.1) :
    Mirrors 0 v (run s n) (run u n) := by
  induction n with
  | zero => exact hm
  | succ n ih =>
    exact (ih (fun j hj => hx j (by omega))).after_step (hx n (by omega))

theorem Trip.copy (h : Trip s y z r) (he : (run u t).pos=(v.1,y+v.2))
    (hd : (run u t).dir=.east) (hb : Same (ahead v (run u t).board) s.board) :
    (run u (t+r)).pos=(v.1-1,z+v.2) ∧ (run u (t+r)).dir=.west ∧
    Same (ahead v (run u (t+r)).board) (run s r).board ∧
    ∀ j, t≤j → j<t+r → v.1≤(run u j).pos.1 := by
  have hm : Mirrors 0 v s (run u t) := by
    refine ⟨?_,hd.trans h.dir.symm,hb⟩
    simp only [he,h.start,addPoint,Int.zero_add]
  have hu := mirror_prefix hm h.inside
  rw [run_add]
  refine ⟨?_,hu.2.1.trans h.back,hu.2.2,?_⟩
  · rw [hu.1,h.stop]
    simp only [addPoint,Prod.mk.injEq]
    exact ⟨by omega,trivial⟩
  · intro j hj hj'
    have hj₀ : j-t<r := by omega
    have hp := mirror_prefix (n:=j-t) hm (fun i hi => h.inside i (by omega))
    have hp' := congrArg Prod.fst hp.1
    rw [←run_add,show t+(j-t)=j by omega] at hp'
    simp only [addPoint] at hp'
    have := h.inside (j-t) hj₀
    omega

#print axioms Chain.append
#print axioms Trip.copy

end LangtonsAnt.FreshPieces.Fold
