import SealTrack

/-!
# A four-block retrospective color law

At a canonical phase-two anchor, every point of a strip column up
to two cells behind the anchor was in the live region four blocks
ago. A backward scan stops at the last visit; failing that it uses
the previously certified live color. No past shape is presumed.
-/
namespace LangtonsAnt.Pigment.Seal
open Fourteen
set_option maxHeartbeats 0
variable {s : State} {d : Int} {j : Nat}

def rel (d : Int) (j : Nat) : Point := (d,(j:Int)-2-d)

def look (u : Nat → Point) (v : Nat → Bool) (p : Point) : Nat → Option Bool
  | 0 => none
  | n+1 => if u n=p then some (!(v n)) else look u v p n

def previous (p : Point) (k : Nat) := look (fun i => (puppet i).1) hue p k

def tint (m : Nat) (d : Int) (j : Nat) : Nat → Bool
  | 0 => (seedColumn d.toNat).testBit j
  | k+1 => (previous (rel (d+2) j) m).getD (tint m (d+2) j k)

theorem past (u : Nat → Point) (v : Nat → Bool)
    (path : ∀ k, (run s k).pos=addPoint s.pos (u k))
    (word : ∀ k, (run s k).board (run s k).pos=v k) (p : Point) (k : Nat) :
    (run s k).board (addPoint s.pos p)=
      (look u v p k).getD (s.board (addPoint s.pos p)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have g := path k
    by_cases eq : u k=p
    · rw [eq] at g
      rw [look,ite_eq_left eq,←g,run_succ]
      change flip (run s k).board (run s k).pos (run s k).pos= !(v k)
      have e : (run s k).board (run s k).pos=v k := word k
      unfold flip
      rw [ite_eq_left rfl,e]
    have ne : addPoint s.pos p≠(run s k).pos := by
      rw [g]
      intro z
      have a := congrArg Prod.fst z
      have b := congrArg Prod.snd z
      simp only [addPoint] at a b
      exact eq (by apply Prod.ext <;> omega)
    rw [look,ite_eq_right eq]
    change flip (run s k).board (run s k).pos (addPoint s.pos p)=_
    rw [flip_other _ ne]
    exact ih



theorem Track.previous (h : Track s) (p : Point) (k : Nat) :
    (run s k).board (addPoint s.pos p)=
      (Seal.previous p k).getD (s.board (addPoint s.pos p)) :=
  past (s:=s) (fun i => (puppet i).1) hue (fun i => (h.follows i).1) h.reads p k

private theorem Track.cycles (h : Track s) (k : Nat) : Track (run s (104*k)) := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [Nat.mul_succ,run_add];exact ih.next.1

theorem Track.shade (h : Track s) (hj : j≤10) (k : Nat) (old : 6≤d+2*(k:Int)) :
    (run s (104*k)).board (addPoint (run s (104*k)).pos (rel d j))=tint 104 d j k := by
  induction k generalizing d with
  | zero =>
    have k : seedStart j≤6 := puppet_table.2.2 ⟨j,by omega⟩
    have pos : addPoint s.pos (rel d j)=seedPoint s.pos.1 (weight s.pos-2) d.toNat j := by
      apply Prod.ext <;> simp only [addPoint,rel,seedPoint,weight] <;> omega
    simp only [Nat.mul_zero,run_zero,pos,tint]
    exact h.matches _ _ hj (by omega)
  | succ k ih =>
    let t := run s (104*k)
    have ht : Track t := (h.cycles k)
    have pos : addPoint (run t 104).pos (rel d j)=addPoint t.pos (rel (d+2) j) := by
      rw [ht.next.2]
      apply Prod.ext <;> simp only [addPoint,rel] <;> omega
    rw [Nat.mul_succ,run_add]
    change (run t 104).board (addPoint (run t 104).pos (rel d j))=_
    rw [pos,ht.previous,tint]
    exact congrArg (Seal.previous (rel (d+2) j) 104).getD (ih (d:=d+2) (by omega))

theorem Track.rear (h : Track s) (hj : j≤10) (hd : -2≤d)
    (k : Nat) (finish : (run s (104*(k+4))).pos=(0,0)) :
    (run s (104*(k+4))).board (rel d j)=tint 104 d j 4 := by
  rw [Nat.mul_add,run_add] at finish ⊢
  have past := (h.cycles k).shade (d:=d) hj 4 (by omega)
  rw [finish,zero_addPoint] at past
  exact past

#print axioms Track.previous
#print axioms Track.shade
#print axioms Track.rear
end LangtonsAnt.Pigment.Seal
