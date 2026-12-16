import QuietHueMirror

/-!
# The replay determines per-site visit parity

A true parity bit means odd visit count during the bracket.
It does not mean black, a particular turn, or a difference
from the original coloring at either endpoint.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HuePair
open Pigment
open Pigment.Chronicle (sites)
open HueMarks (Word replay Pattern mark toggles mask)
open XorArea (support)

def oddSites (s : State) (n : Nat) := (sites s n).map (mark s n)

def parity (w : Word) : Word := oddSites (replay w) w.length

def combine (u v : Word) := List.zipWith (fun a b => a ^^ b) u v

variable {s t : State} {a n j : Nat} {w : Word}

theorem relative (s : State) (n j : Nat) : mark s n (run s j).pos=toggles s j n := by
  have hh := HueMarks.timeline s 0 j n
  simpa [mark,XorArea.support_mem] using hh

theorem equal (h : Pattern s t n) : oddSites s n=oddSites t n := by
  have aux (k : Nat) (hk : k≤n) :
      (sites s k).map (mark s n)=(sites t k).map (mark t n) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [sites,sites,HueMarks.discovered h (by omega : k<n)]
      split
      · rw [List.map_cons,List.map_cons,relative,relative,
          HueMarks.parity h (by omega : k<n) (Nat.le_refl n),ih (by omega)]
      exact ih (by omega)
  exact aux n (Nat.le_refl _)

theorem pair_bit (s : State) (a n : Nat) (p : Point)
    (hp : p∈sites (run s a) n) :
    (mark s a p ^^ mark (run s a) n p)=mark s (a+n) p := by
  obtain ⟨j,_,rfl⟩ := Chronicle.mem_sites.mp hp
  rw [relative,←run_add]
  exact (HueMarks.timeline s a j n).symm

theorem pair_list (s : State) (a n : Nat) (xs : List Point)
    (h : xs⊆sites (run s a) n) :
    combine (xs.map (mark s a)) (xs.map (mark (run s a) n))=
      xs.map (mark s (a+n)) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    change (_ ^^ _) :: combine _ _=_ :: _
    rw [pair_bit s a n p (h (List.mem_cons_self ..)),
      ih (fun {_} hx => h (List.mem_cons_of_mem _ hx))]

theorem coupled (h : Pattern (replay w) (run s a) n) (hw : w.length=n) :
    combine (mask s a n false) (parity w)=mask s a n true := by
  rw [parity,hw,equal h]
  exact pair_list s a n _ (fun {_} x => x)

end LangtonsAnt.BlackCountBound.Sluice.HuePair
