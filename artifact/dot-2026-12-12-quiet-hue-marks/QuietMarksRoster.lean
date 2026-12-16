import QuietMarksTotal

/-!
# The tape-and-mask roster

For each compatible Calyx row allow masks with at most k marks
on its distinct sites only. The mask charge is the truncated
Pascal volume at the row's actual number of discoveries.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueMarks
open Pigment
open Pigment.Gloss (book volume)
open Pigment.Prism (tree span)

abbrev Key := Word × Word

def row (k : Nat) (w : Word) : List Key :=
  (book (fun _ => false) (span w) k).map (fun u => (w,u))

def roster (n k : Nat) := (tree n).flatMap (row k)

def size (n k : Nat) := (roster n k).length

variable {s : State} {a n k : Nat} {right : Bool} {w u : Word}

theorem reverse_mem (u : Word) (h : u.reverse.count true≤k) :
    u.reverse∈book (fun _ => false) u.length k := by
  induction u generalizing k with
  | nil => simp [book]
  | cons b u ih =>
    rw [List.reverse_cons] at h ⊢
    rw [List.length_cons]
    cases k with
    | zero =>
      rw [book,Gloss.ending]
      cases b <;> simp [List.count_append] at h ⊢
      exact ih (by simpa)
    | succ k =>
      rw [book,List.mem_append,Gloss.ending,Gloss.ending]
      cases b <;> simp [List.count_append] at h ⊢ <;> exact ih (by simpa)

theorem mask_mem (h : u.count true≤k) :
    u∈book (fun _ => false) u.length k := by
  simpa using reverse_mem (k:=k) u.reverse (by simpa)

theorem admitted (hw : w∈tree n) (hl : u.length=span w) (hk : u.count true≤k) :
    (w,u)∈roster n k := by
  refine List.mem_flatMap.mpr ⟨w,hw,List.mem_map.mpr ⟨u,?_,rfl⟩⟩
  rw [←hl]
  exact mask_mem hk

theorem stored (h : cost s (a+anchor right n)≤k) :
    (Ledger.tape (run s a) n,mask s a n right)∈roster n k :=
  admitted (physical _ _) (length _ _ _ _) (Nat.le_trans (sparse _ _ _ _) h)

theorem row_length (w : Word) (k : Nat) : (row k w).length=volume (span w) k := by
  rw [row,List.length_map,Gloss.length]

theorem price (n k : Nat) :
    size n k=((tree n).map fun w => volume (span w) k).sum := by
  simp only [size,roster,List.length_flatMap,row_length]

theorem per_row (D : List Word) (h : ∀ w∈D, span w≤n) (k : Nat) :
    (D.map fun w => volume (span w) k).sum≤D.length*volume n k := by
  induction D with
  | nil => simp
  | cons w D ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (_*_)]
    exact Nat.add_le_add (Gloss.mono (h w (List.mem_cons_self ..)))
      (ih (fun v hv => h v (List.mem_cons_of_mem _ hv)))

theorem budget (n k : Nat) : size n k≤Lexicon.count n*volume n k := by
  rw [price]
  exact per_row _ (fun _ hw => (Prism.limits hw).2) k

theorem geometric (n k : Nat) : 10^n*size n k≤14*17^n*volume n k := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (budget n k))
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Calyx.exponential n)

theorem polynomial (n k : Nat) : 10^n*size n k≤14*17^n*(n+1)^k :=
  Nat.le_trans (geometric n k) (Nat.mul_le_mul_left _ (Gloss.upper _ _))

end LangtonsAnt.BlackCountBound.Sluice.HueMarks
