import QuietMarksPattern

/-!
# Sparse endpoint masks indexed by discoveries, not all queries

Chronicle.sites lists each queried point once in reverse order of
first appearance. The equivalence relation on queries determines
those list indices. Mask bits record membership in the difference
set at a selected endpoint; no changes outside this site list
need to be sent individually.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueMarks
open Pigment
open Pigment.Chronicle (sites)
open XorArea (support)

def anchor (right : Bool) (n : Nat) := if right then n else 0

def offset (s : State) (n j : Nat) :=
  (sites s n).idxOf (run s j).pos

def mark (s : State) (i : Nat) (p : Point) := decide (p∈support s i)

def mask (s : State) (a n : Nat) (right : Bool) : Word :=
  (sites (run s a) n).map (mark s (a+anchor right n))

def entry (w u : Word) (j : Nat) :=
  u[offset (replay w) w.length j]?.getD false

variable {s t : State} {a n j k : Nat} {w : Word}

theorem discovered (h : Pattern s t n) (hj : j<n) :
    Chronicle.fresh s j=Chronicle.fresh t j := by
  rw [Bool.eq_iff_iff,Chronicle.fresh_iff,Chronicle.fresh_iff]
  exact ⟨fun he i hi hu => he i hi ((h i (by omega) j hj).mpr hu),
    fun he i hi hu => he i hi ((h i (by omega) j hj).mp hu)⟩

theorem aligned (h : Pattern s t n) (hj : j<n) (hk : k≤n) :
    offset s k j=offset t k j := by
  unfold offset
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sites,sites,discovered h (by omega : k<n)]
    split
    · simp only [List.idxOf_cons,beq_iff_eq,h k (by omega) j hj,ih (by omega)]
    exact ih (by omega)

theorem entry_eq (h : Pattern (replay w) (run s a) n) (hw : w.length=n)
    (hj : j<n) (right : Bool) :
    entry w (mask s a n right) j=mark s (a+anchor right n) (run s (a+j)).pos := by
  have hs : (run (run s a) j).pos∈sites (run s a) n :=
    Chronicle.mem_sites.mpr ⟨j,hj,rfl⟩
  have hx := List.idxOf_lt_length_iff.mpr hs
  rw [entry,hw,aligned h hj (Nat.le_refl n),mask,offset,List.getElem?_map,
    List.getElem?_eq_getElem hx,List.getElem_idxOf hx,run_add]
  rfl

theorem length (s : State) (a n : Nat) (right : Bool) :
    (mask s a n right).length=Prism.span (Ledger.tape (run s a) n) := by
  rw [mask,List.length_map,Prism.length]
  rfl

theorem sparse (s : State) (a n : Nat) (right : Bool) :
    (mask s a n right).count true≤(support s (a+anchor right n)).length := by
  rw [mask,List.count_eq_length_filter,List.filter_map,List.length_map]
  apply List.Nodup.length_le_of_subset ((Chronicle.distinct_sites _ _).filter _)
  intro p hp
  have := (List.mem_filter.mp hp).2
  simpa [mark] using this

end LangtonsAnt.BlackCountBound.Sluice.HueMarks
