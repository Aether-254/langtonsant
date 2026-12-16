import SnowTariff

/-!
# A two-weight discovery checker

A fresh white query earns u+v, a fresh black one v and a revisit
nothing. A table may forget the initial part of its read history
after any transition. It may charge the cheaper revisit price only
when the ending suffix is an actual geometric return cue. The cue
word encodes times [n−length,n), and the guaranteed revisit is at n.
All checks are on the real transition payload, including the start row.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Glaze
open Survey

structure Rate where
  u : Nat
  v : Nat
  step : Nat
  start : Nat

def edge (r : Rate) (tab : List Row) (x : Row) (b : Bool) (fee : Nat) :=
  match tab[if b then x.left else x.right]? with
  | none => false
  | some y => y.past.isSuffixOf (x.past++[b]) && decide (fee+y.credit≤r.step+x.credit)

def legal (r : Rate) (tab : List Row) (x : Row) :=
  if x.cue=[] then edge r tab x false (r.u+r.v) && edge r tab x true r.v
  else x.cue.isSuffixOf x.past && closes x.cue && edge r tab x (!bits x.cue 0) 0

def check (r : Rate) (tab : List Row) :=
  match tab with
  | [] => false
  | x::_ => decide (x.past=[] ∧ x.credit≤r.start) && tab.all (legal r tab)

def fee (r : Rate) (s : State) (n : Nat) : Nat :=
  if Survey.fresh s n then (if readColor s n then r.v else r.u+r.v) else 0

variable {s : State} {n m : Nat} {tab : List Row} {x : Row} {r : Rate}

theorem earn (r : Rate) (s : State) (n : Nat) :
    r.u*white s (n+1)+r.v*reach s (n+1)=
      r.u*white s n+r.v*reach s n+fee r s n := by
  rw [white_step]
  unfold tick fee reach
  rw [advance]
  cases Survey.fresh s n <;> cases readColor s n <;> simp [Nat.mul_add] <;> omega

private theorem along (h : Tail s n x.past)
    (he : edge r tab x (readColor s n) m=true) (ha : fee r s n≤m) :
    ∃ y∈tab, Tail s (n+1) y.past ∧ fee r s n+y.credit≤r.step+x.credit := by
  unfold edge at he
  split at he
  · contradiction
  next y hy =>
    rw [Bool.and_eq_true,decide_eq_true_eq] at he
    exact ⟨y,List.mem_of_getElem? hy,h.extend.keep he.1,by omega⟩

theorem transition (h : Tail s n x.past) (hl : legal r tab x=true) :
    ∃ y∈tab, Tail s (n+1) y.past ∧ fee r s n+y.credit≤r.step+x.credit := by
  unfold legal at hl
  split at hl
  · rw [Bool.and_eq_true] at hl
    cases he : readColor s n with
    | false =>
      refine along (m:=r.u+r.v) h ?_ ?_
      · rw [he];exact hl.1
      · cases hf : Survey.fresh s n <;> simp [fee,hf,he]
    | true =>
      refine along (m:=r.v) h ?_ ?_
      · rw [he];exact hl.2
      · cases hf : Survey.fresh s n <;> simp [fee,hf,he]
  · rw [Bool.and_eq_true,Bool.and_eq_true] at hl
    obtain ⟨hf,he⟩ := (h.keep hl.1.1).forced hl.1.2
    refine along (m:=0) h ?_ ?_
    · rw [he];exact hl.2
    · simp [fee,hf]

theorem accounting (hc : check r tab=true) (s : State) (n : Nat) :
    ∃ x∈tab, Tail s n x.past ∧
      r.u*white s n+r.v*reach s n+x.credit≤r.step*n+r.start := by
  cases tab with
  | nil => contradiction
  | cons x xs =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
    induction n with
    | zero =>
      refine ⟨x,List.mem_cons_self,?_,?_⟩
      · rw [hc.1.1];exact Tail.empty s
      · simpa [white,reach,arrivals] using hc.1.2
    | succ n ih =>
      obtain ⟨y,hy,hp,ht⟩ := ih
      obtain ⟨z,hz,hh,he⟩ := transition hp (hc.2 y hy)
      exact ⟨z,hz,hh,by rw [earn,Nat.mul_succ];omega⟩

theorem ceiling (hc : check r tab=true) (s : State) (n : Nat) :
    r.u*white s n+r.v*reach s n≤r.step*n+r.start := by
  obtain ⟨x,_,_,h⟩ := accounting hc s n
  omega

#print axioms earn
#print axioms transition
#print axioms accounting
#print axioms ceiling
end LangtonsAnt.Oblique.Clock.Snow.Glaze

/-!
# A sharp small weighted certificate

The first row is empty history, credit 23. The table uses
132 states and 24 distinct nonempty return cues.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Glaze
open Survey

private def R := false
private def L := true

def rate : Rate := ⟨10,1,7,23⟩

def table : List Row :=
  [⟨[], 23, 1, 0, []⟩,
   ⟨[R], 19, 2, 0, []⟩,
   ⟨[R,R], 15, 3, 4, []⟩,
   ⟨[R,R,R], 11, 5, 4, []⟩,
   ⟨[L], 16, 6, 4, []⟩,
   ⟨[R,R,R,R], 7, 0, 7, [R,R,R,R]⟩,
   ⟨[L,R], 12, 8, 4, []⟩,
   ⟨[R,R,R,L], 14, 9, 4, []⟩,
   ⟨[L,R,R], 8, 10, 11, []⟩,
   ⟨[R,R,R,L,R], 10, 12, 4, []⟩,
   ⟨[L,R,R,R], 0, 5, 0, [L,R,R,R]⟩,
   ⟨[L,R,R,L], 14, 13, 4, []⟩,
   ⟨[R,R,R,L,R,R], 6, 10, 14, []⟩,
   ⟨[L,R,R,L,R], 10, 15, 4, []⟩,
   ⟨[R,R,R,L,R,R,L], 12, 16, 4, []⟩,
   ⟨[L,R,R,L,R,R], 6, 10, 17, []⟩,
   ⟨[R,R,R,L,R,R,L,R], 8, 18, 19, []⟩,
   ⟨[L,R,R,L,R,R,L], 12, 20, 4, []⟩,
   ⟨[R,R,R,L,R,R,L,R,R], 4, 10, 21, []⟩,
   ⟨[R,R,R,L,R,R,L,R,L], 14, 22, 4, []⟩,
   ⟨[L,R,R,L,R,R,L,R], 8, 23, 24, []⟩,
   ⟨[R,R,R,L,R,R,L,R,R,L], 10, 25, 4, []⟩,
   ⟨[R,R,R,L,R,R,L,R,L,R], 10, 26, 4, []⟩,
   ⟨[L,R,R,L,R,R,L,R,R], 4, 10, 27, []⟩,
   ⟨[L,R,R,L,R,R,L,R,L], 14, 28, 4, []⟩,
   ⟨[R,R,R,L,R,R,L,R,R,L,R], 6, 29, 30, []⟩,
   ⟨[R,R,R,L,R,R,L,R,L,R,R], 6, 10, 31, []⟩,
   ⟨[L,R,R,L,R,R,L,R,R,L], 10, 32, 4, []⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R], 10, 33, 4, []⟩,
   ⟨[R,R,R,L,R,R,L,R,R,L,R,R], 2, 0, 34, [R,R,R,L,R,R,L,R,R,L,R,R]⟩,
   ⟨[R,R,L,R,R,L,R,R,L,R,L], 12, 35, 4, []⟩,
   ⟨[R,R,R,L,R,R,L,R,L,R,R,L], 12, 36, 4, []⟩,
   ⟨[L,R,R,L,R,R,L,R,R,L,R], 6, 37, 30, []⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R], 6, 10, 38, []⟩,
   ⟨[R,R,L,R,R,L,R,R,L,R,R,L], 9, 0, 4, [R,R,L,R,R,L,R,R,L,R,R,L]⟩,
   ⟨[R,R,L,R,R,L,R,R,L,R,L,R], 8, 39, 40, []⟩,
   ⟨[R,R,R,L,R,R,L,R,L,R,R,L,R], 8, 41, 42, []⟩,
   ⟨[L,R,R,L,R,R,L,R,R,L,R,R], 0, 10, 0, [L,R,R,L,R,R,L,R,R,L,R,R]⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R,L], 12, 43, 4, []⟩,
   ⟨[R,R,L,R,R,L,R,R,L,R,L,R,R], 4, 10, 44, []⟩,
   ⟨[R,R,L,R,R,L,R,R,L,R,L,R,L], 14, 45, 4, []⟩,
   ⟨[R,R,R,L,R,R,L,R,L,R,R,L,R,R], 4, 10, 46, []⟩,
   ⟨[R,R,R,L,R,R,L,R,L,R,R,L,R,L], 14, 47, 4, []⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R,L,R], 8, 48, 49, []⟩,
   ⟨[R,R,L,R,R,L,R,R,L,R,L,R,R,L], 10, 50, 4, []⟩,
   ⟨[R,R,L,R,R,L,R,R,L,R,L,R,L,R], 10, 51, 4, []⟩,
   ⟨[R,R,R,L,R,R,L,R,L,R,R,L,R,R,L], 10, 52, 4, []⟩,
   ⟨[R,R,R,L,R,R,L,R,L,R,R,L,R,L,R], 10, 53, 4, []⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R,L,R,R], 4, 10, 54, []⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R,L,R,L], 14, 55, 4, []⟩,
   ⟨[R,R,L,R,R,L,R,R,L,R,L,R,R,L,R], 6, 56, 57, []⟩,
   ⟨[R,R,L,R,R,L,R,R,L,R,L,R,L,R,R], 6, 10, 58, []⟩,
   ⟨[R,R,R,L,R,R,L,R,L,R,R,L,R,R,L,R], 6, 0, 59, [R,R,R,L,R,R,L,R,L,R,R,L,R,R,L,R]⟩,
   ⟨[R,R,R,L,R,R,L,R,L,R,R,L,R,L,R,R], 6, 10, 60, []⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R,L,R,R,L], 10, 61, 4, []⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R,L,R,L,R], 10, 62, 4, []⟩,
   ⟨[R,R,L,R,R,L,R,R,L,R,L,R,R,L,R,R], 2, 0, 63, [R,R,L,R,R,L,R,R,L,R,L,R,R,L,R,R]⟩,
   ⟨[R,L,R,R,L,R,R,L,R,L,R,R,L,R,L], 12, 64, 4, []⟩,
   ⟨[R,R,L,R,R,L,R,R,L,R,L,R,L,R,R,L], 12, 65, 4, []⟩,
   ⟨[R,L,R,R,L,R,L,R,R,L,R,R,L,R,L], 13, 66, 4, []⟩,
   ⟨[R,R,R,L,R,R,L,R,L,R,R,L,R,L,R,R,L], 12, 67, 4, []⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R,L,R,R,L,R], 0, 15, 0, [L,R,R,L,R,R,L,R,L,R,R,L,R,R,L,R]⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R,L,R,L,R,R], 6, 10, 68, []⟩,
   ⟨[R,L,R,R,L,R,R,L,R,L,R,R,L,R,R,L], 9, 0, 4, [R,L,R,R,L,R,R,L,R,L,R,R,L,R,R,L]⟩,
   ⟨[R,L,R,R,L,R,R,L,R,L,R,R,L,R,L,R], 8, 69, 70, []⟩,
   ⟨[R,R,L,R,R,L,R,R,L,R,L,R,L,R,R,L,R], 8, 71, 72, []⟩,
   ⟨[R,L,R,R,L,R,L,R,R,L,R,R,L,R,L,R], 9, 0, 4, [R,L,R,R,L,R,L,R,R,L,R,R,L,R,L,R]⟩,
   ⟨[R,R,R,L,R,R,L,R,L,R,R,L,R,L,R,R,L,R], 8, 73, 74, []⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R,L,R,L,R,R,L], 12, 75, 4, []⟩,
   ⟨[R,L,R,R,L,R,R,L,R,L,R,R,L,R,L,R,R], 4, 10, 76, []⟩,
   ⟨[R,L,R,R,L,R,R,L,R,L,R,R,L,R,L,R,L], 14, 77, 4, []⟩,
   ⟨[R,R,L,R,R,L,R,R,L,R,L,R,L,R,R,L,R,R], 4, 10, 78, []⟩,
   ⟨[R,R,L,R,R,L,R,R,L,R,L,R,L,R,R,L,R,L], 14, 79, 4, []⟩,
   ⟨[R,R,R,L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,R], 4, 10, 80, []⟩,
   ⟨[L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,L], 12, 81, 4, []⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R,L,R,L,R,R,L,R], 8, 82, 74, []⟩,
   ⟨[R,L,R,R,L,R,R,L,R,L,R,R,L,R,L,R,R,L], 10, 83, 4, []⟩,
   ⟨[R,L,R,R,L,R,R,L,R,L,R,R,L,R,L,R,L,R], 10, 84, 4, []⟩,
   ⟨[R,R,L,R,R,L,R,R,L,R,L,R,L,R,R,L,R,R,L], 10, 85, 4, []⟩,
   ⟨[R,R,L,R,R,L,R,R,L,R,L,R,L,R,R,L,R,L,R], 10, 86, 4, []⟩,
   ⟨[R,R,R,L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,R,L], 9, 0, 4, [R,R,R,L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,R,L]⟩,
   ⟨[L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,L,R], 8, 87, 88, []⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,R], 4, 10, 89, []⟩,
   ⟨[R,L,R,R,L,R,R,L,R,L,R,R,L,R,L,R,R,L,R], 6, 90, 74, []⟩,
   ⟨[R,L,R,R,L,R,R,L,R,L,R,R,L,R,L,R,L,R,R], 6, 10, 91, []⟩,
   ⟨[R,R,L,R,R,L,R,R,L,R,L,R,L,R,R,L,R,R,L,R], 5, 0, 92, [R,R,L,R,R,L,R,R,L,R,L,R,L,R,R,L,R,R,L,R]⟩,
   ⟨[R,R,L,R,R,L,R,R,L,R,L,R,L,R,R,L,R,L,R,R], 6, 10, 93, []⟩,
   ⟨[L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,L,R,R], 4, 10, 94, []⟩,
   ⟨[L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,L,R,L], 14, 95, 4, []⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,R,L], 1, 20, 0, [L,R,R,L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,R,L]⟩,
   ⟨[R,L,R,R,L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,R], 0, 0, 89, [R,L,R,R,L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,R]⟩,
   ⟨[R,L,R,R,L,R,R,L,R,L,R,R,L,R,L,R,L,R,R,L], 12, 96, 4, []⟩,
   ⟨[L,R,R,L,R,L,R,L,R,R,L,R,R,L,R,L], 12, 97, 4, []⟩,
   ⟨[R,R,L,R,R,L,R,R,L,R,L,R,L,R,R,L,R,L,R,R,L], 12, 98, 4, []⟩,
   ⟨[L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,L,R,R,L], 10, 99, 4, []⟩,
   ⟨[L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,L,R,L,R], 10, 100, 4, []⟩,
   ⟨[R,L,R,R,L,R,R,L,R,L,R,R,L,R,L,R,L,R,R,L,R], 8, 101, 102, []⟩,
   ⟨[L,R,R,L,R,L,R,L,R,R,L,R,R,L,R,L,R], 8, 103, 104, []⟩,
   ⟨[R,R,L,R,R,L,R,R,L,R,L,R,L,R,R,L,R,L,R,R,L,R], 8, 105, 106, []⟩,
   ⟨[L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,L,R,R,L,R], 0, 15, 0, [L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,L,R,R,L,R]⟩,
   ⟨[L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,L,R,L,R,R], 6, 10, 107, []⟩,
   ⟨[R,L,R,R,L,R,R,L,R,L,R,R,L,R,L,R,L,R,R,L,R,R], 4, 10, 108, []⟩,
   ⟨[R,R,L,R,R,L,R,L,R,R,L,R,L,R,L,R,R,L,R,L], 14, 109, 4, []⟩,
   ⟨[L,R,L,R,R,L,R,R,L,R,L,R,R], 4, 10, 110, []⟩,
   ⟨[L,R,R,L,R,L,R,L,R,R,L,R,R,L,R,L,R,L], 14, 111, 4, []⟩,
   ⟨[R,R,L,R,R,L,R,R,L,R,L,R,L,R,R,L,R,L,R,R,L,R,R], 4, 10, 112, []⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,L,R,R,L,R,L,R,R,L,R,L], 14, 113, 4, []⟩,
   ⟨[L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,L,R,L,R,R,L], 12, 114, 4, []⟩,
   ⟨[R,L,R,R,L,R,R,L,R,L,R,R,L,R,L,R,L,R,R,L,R,R,L], 10, 115, 4, []⟩,
   ⟨[R,R,L,R,R,L,R,L,R,R,L,R,L,R,L,R,R,L,R,L,R], 10, 116, 4, []⟩,
   ⟨[L,R,L,R,R,L,R,R,L,R,L,R,R,L], 10, 117, 4, []⟩,
   ⟨[L,R,R,L,R,L,R,L,R,R,L,R,R,L,R,L,R,L,R], 10, 118, 4, []⟩,
   ⟨[R,R,L,R,R,L,R,R,L,R,L,R,L,R,R,L,R,L,R,R,L,R,R,L], 9, 0, 4, [R,R,L,R,R,L,R,R,L,R,L,R,L,R,R,L,R,L,R,R,L,R,R,L]⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,L,R,R,L,R,L,R,R,L,R,L,R], 10, 119, 4, []⟩,
   ⟨[L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,L,R,L,R,R,L,R], 8, 120, 121, []⟩,
   ⟨[R,L,R,R,L,R,R,L,R,L,R,R,L,R,L,R,L,R,R,L,R,R,L,R], 5, 0, 92, [R,L,R,R,L,R,R,L,R,L,R,R,L,R,L,R,L,R,R,L,R,R,L,R]⟩,
   ⟨[R,R,L,R,R,L,R,L,R,R,L,R,L,R,L,R,R,L,R,L,R,R], 4, 10, 122, []⟩,
   ⟨[L,R,L,R,R,L,R,R,L,R,L,R,R,L,R], 6, 123, 57, []⟩,
   ⟨[L,R,R,L,R,L,R,L,R,R,L,R,R,L,R,L,R,L,R,R], 0, 10, 0, [L,R,R,L,R,L,R,L,R,R,L,R,R,L,R,L,R,L,R,R]⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,L,R,R,L,R,L,R,R,L,R,L,R,R], 4, 10, 124, []⟩,
   ⟨[L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,L,R,L,R,R,L,R,R], 4, 10, 125, []⟩,
   ⟨[L,R,L,R,R,L,R,L,R,R,L,R,L,R,L,R,R,L,R,L], 14, 126, 4, []⟩,
   ⟨[R,R,L,R,R,L,R,L,R,R,L,R,L,R,L,R,R,L,R,L,R,R,L], 10, 127, 4, []⟩,
   ⟨[L,R,L,R,R,L,R,R,L,R,L,R,R,L,R,R], 0, 10, 0, [L,R,L,R,R,L,R,R,L,R,L,R,R,L,R,R]⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,L,R,R,L,R,L,R,R,L,R,L,R,R,L], 3, 13, 0, [L,R,R,L,R,R,L,R,L,R,L,R,R,L,R,L,R,R,L,R,L,R,R,L]⟩,
   ⟨[L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,L,R,L,R,R,L,R,R,L], 1, 20, 0, [L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,L,R,L,R,R,L,R,R,L]⟩,
   ⟨[L,R,L,R,R,L,R,L,R,R,L,R,L,R,L,R,R,L,R,L,R], 10, 128, 4, []⟩,
   ⟨[R,R,L,R,R,L,R,L,R,R,L,R,L,R,L,R,R,L,R,L,R,R,L,R], 2, 0, 129, [R,R,L,R,R,L,R,L,R,R,L,R,L,R,L,R,R,L,R,L,R,R,L,R]⟩,
   ⟨[L,R,L,R,R,L,R,L,R,R,L,R,L,R,L,R,R,L,R,L,R,R], 4, 10, 130, []⟩,
   ⟨[R,L,R,R,L,R,L,R,R,L,R,L,R,L,R,R,L,R,L,R,R,L,R,L], 9, 0, 4, [R,L,R,R,L,R,L,R,R,L,R,L,R,L,R,R,L,R,L,R,R,L,R,L]⟩,
   ⟨[L,R,L,R,R,L,R,L,R,R,L,R,L,R,L,R,R,L,R,L,R,R,L], 10, 131, 4, []⟩,
   ⟨[L,R,L,R,R,L,R,L,R,R,L,R,L,R,L,R,R,L,R,L,R,R,L,R], 0, 15, 0, [L,R,L,R,R,L,R,L,R,R,L,R,L,R,L,R,R,L,R,L,R,R,L,R]⟩]

def cues : List (List Bool) :=
  ((table.map Row.cue).filter (fun w => !w.isEmpty)).eraseDups

theorem first_row : table[0]?=some ⟨[],23,1,0,[]⟩ := rfl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
theorem shape : table.length=132 ∧ cues.length=24 ∧
    cues.all (fun w => decide (w.length≤24))=true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 4096 in
theorem checked : check rate table=true := by decide +kernel

theorem bound (s : State) (n : Nat) :
    10*white s n+reach s n≤7*n+23 := by
  simpa [rate] using ceiling checked s n

theorem blank {s : State} (hn : ∀ p, s.board p=false) (n : Nat) :
    11*reach s n≤7*n+21 := by
  have h := empty_bound hn n
  have h₁ := (gap s 0 n).2
  rw [Nat.zero_add,show reach s 0=0 from rfl] at h₁
  omega

theorem finite {s : State} {ps : List Point} (h : ∀ p, s.board p=true → p∈ps)
    (n : Nat) : 11*reach s n≤7*n+10*ps.length+23 := by
  have he := charge h n
  have := bound s n
  omega

theorem endpoint (f : FiniteState) (n : Nat) :
    11*reach f.toState n≤7*n+10*f.black.length+(if f.black.length=0 then 21 else 23) := by
  split
  next h =>
    have hm : ∀ p, f.toState.board p=false := by
      intro p
      have : f.black=[] := List.eq_nil_of_length_eq_zero h
      simp [FiniteState.toState,this]
    have := blank hm n
    omega
  next =>
    exact finite (s:=f.toState) (ps:=f.black) (fun _ h => of_decide_eq_true h) n

#print axioms first_row
#print axioms shape
#print axioms checked
#print axioms bound
#print axioms blank
#print axioms finite
#print axioms endpoint
end LangtonsAnt.Oblique.Clock.Snow.Glaze

/-!
# Exact interpolation, now from 3/5 through 7/11

The old and new endpoints have determinant one. Nonnegative
integral coefficients suffice to interpolate all natural inputs.
The upper and lower bounds agree separately at every black count.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Glaze
open Survey

variable {p q B C n V a b : Nat}

private theorem combine (α β d e : Nat)
    (hl : 8*V≤5*n+8*B+d) (hu : 11*V≤7*n+10*B+e) :
    (8*α+11*β)*V≤(5*α+7*β)*n+(8*α+10*β)*B+(d*α+e*β) := by
  have h₁ := Nat.mul_le_mul_left α hl
  have h₂ := Nat.mul_le_mul_left β hu
  simp only [Nat.mul_add,Nat.mul_left_comm α 8,Nat.mul_left_comm α 5,Nat.mul_comm α d] at h₁
  simp only [Nat.mul_add,Nat.mul_left_comm β 11,Nat.mul_left_comm β 7,
    Nat.mul_left_comm β 10,Nat.mul_comm β e] at h₂
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

theorem ceiling_at (hp : 3*q≤5*p) (hq : 11*p≤7*q)
    (f : FiniteState) (n : Nat) :
    q*reach f.toState n≤p*n+Snow.price p q f.black.length := by
  by_cases hm : 8*p≤5*q
  · exact Snow.ceiling_at hp hm f n
  let α := 7*q-11*p
  let β := 8*p-5*q
  have el : 8*α+11*β=q := by omega
  have et : 5*α+7*β=p := by omega
  have eb : 8*α+10*β=slope p q := by unfold slope;omega
  have he := endpoint f n
  unfold Snow.price
  split
  next hz =>
    rw [ite_eq_left hz] at he
    have hl : 8*reach f.toState n≤5*n+8*f.black.length+16 := by
      have hu := bill (a:=9) (b:=16) (by decide) (by decide) (by decide) f n
      unfold Invoice at hu
      omega
    have h := combine α β 16 21 hl he
    rw [el,et,eb,show 16*α+21*β=7*q-8*p by omega,Nat.add_assoc] at h
    exact h
  next hz =>
    rw [ite_eq_right hz] at he
    have hl : 8*reach f.toState n≤5*n+8*f.black.length+17 :=
      bill (a:=8) (b:=17) (by decide) (by decide) (by decide) f n
    have h := combine α β 17 23 hl he
    rw [el,et,eb,show 17*α+23*β=4*q-3*p by omega,Nat.add_assoc] at h
    exact h

theorem rail_price (hq : 11*p≤7*q) (hB : 0<B) :
    q*(6*B+4)=p*(8*B+3)+Snow.price p q B := by
  have es : 6*q=8*p+slope p q := by unfold slope;omega
  have el := congrArg (fun n => n*B) es
  change 6*q*B=(8*p+slope p q)*B at el
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc] at el
  rw [Snow.price,ite_eq_right (by omega),Nat.mul_add,Nat.mul_add,Nat.mul_left_comm q 6,
    Nat.mul_left_comm p 8]
  omega

theorem attains (hq : 11*p≤7*q) (B : Nat) :
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧
      ∃ n, q*reach f.toState n=p*n+Snow.price p q B := by
  by_cases h : B=0
  · subst B
    obtain ⟨hd,hn,_,hv,_⟩ := Rail.even 0
    refine ⟨Rail.evenLine 0,hd,hn,8*0+8,?_⟩
    rw [hv]
    simp only [Snow.price,Nat.mul_zero,ite_true,Nat.zero_add]
    omega
  · have hb : 0<B := by omega
    obtain ⟨hd,hn,_,hv,_⟩ := Rail.odd hb
    refine ⟨Rail.oddLine B,hd,hn,8*B+3,?_⟩
    rw [hv]
    exact rail_price hq hb

theorem fixed (hp : 3*q≤5*p) (hq : 11*p≤7*q) (B C : Nat) :
    (∀ f : FiniteState, f.black.Nodup → f.black.length=B →
      ∀ n, q*reach f.toState n≤p*n+C) ↔ Snow.price p q B≤C := by
  constructor
  · intro h
    obtain ⟨f,hd,hb,n,he⟩ := attains hq B
    have := h f hd hb n
    omega
  · intro h f _ hb n
    have := ceiling_at hp hq f n
    rw [hb] at this
    omega

theorem endpoint_exact (B C : Nat) :
    (∀ f : FiniteState, f.black.Nodup → f.black.length=B →
      ∀ n, 11*reach f.toState n≤7*n+C) ↔
      10*B+(if B=0 then 21 else 23)≤C := by
  rw [fixed (by decide) (by decide)] <;> rfl

#print axioms ceiling_at
#print axioms rail_price
#print axioms attains
#print axioms fixed
#print axioms endpoint_exact
end LangtonsAnt.Oblique.Clock.Snow.Glaze

/-!
# Exact affine criterion

For a linear price per initial mark plus a constant, the three
necessary examples are independent of the table. They are also
sufficient throughout the enlarged interval.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Glaze
open Survey

variable {p q a b : Nat}

theorem force
    (h : ∀ f : FiniteState, f.black.Nodup → ∀ n, q*reach f.toState n≤p*n+a*f.black.length+b) :
    6*q≤8*p+a ∧ 7*q≤8*p+b ∧ 10*q≤11*p+a+b := by
  have h₀ := h finiteBlank (by decide) 8
  have h₁ := h notch (by decide) 11
  have h₂ := h (train (b+1)) (train_unique _) (8*(b+1))
  rw [witnesses.1,show finiteBlank.black.length=0 from rfl,Nat.mul_zero,Nat.mul_comm q 7,
    Nat.mul_comm p 8] at h₀
  rw [witnesses.2,show notch.black.length=1 from rfl,Nat.mul_one,Nat.mul_comm q 10,
    Nat.mul_comm p 11] at h₁
  rw [(train_counts _).1,train_size,←Nat.mul_assoc q 6,←Nat.mul_assoc p 8,
    Nat.mul_comm q 6,Nat.mul_comm p 8] at h₂
  refine ⟨?_,by omega,h₁⟩
  apply Nat.le_of_not_lt
  intro hn
  have hk := Nat.mul_le_mul_right (b+1) (show 8*p+a+1≤6*q from hn)
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at hk
  omega

theorem affine (hp : 3*q≤5*p) (hq : 11*p≤7*q) (a b : Nat) :
    (∀ f : FiniteState, f.black.Nodup → ∀ n,
      q*reach f.toState n≤p*n+a*f.black.length+b) ↔
    6*q≤8*p+a ∧ 7*q≤8*p+b ∧ 10*q≤11*p+a+b := by
  refine ⟨force,?_⟩
  rintro ⟨hl,hm,hu⟩ f _ n
  have hv := ceiling_at hp hq f n
  unfold Snow.price at hv
  by_cases he : f.black.length=0
  · rw [he,Nat.mul_zero,ite_eq_left rfl] at hv
    rw [he,Nat.mul_zero]
    omega
  · have hgap : slope p q≤a := by unfold slope;omega
    have ht := Nat.mul_le_mul_right (f.black.length-1) hgap
    have hn : f.black.length=f.black.length-1+1 := by omega
    have hc : slope p q+(4*q-3*p)≤a+b := by unfold slope;omega
    rw [ite_eq_right he] at hv
    rw [hn,Nat.mul_succ] at hv
    rw [hn,Nat.mul_succ]
    omega

theorem endpoint_price (a b : Nat) :
    (∀ f : FiniteState, f.black.Nodup → ∀ n,
      11*reach f.toState n≤7*n+a*f.black.length+b) ↔
    10≤a ∧ 21≤b ∧ 33≤a+b := by
  rw [affine (by decide) (by decide)]
  omega

/-- A third independent obstruction to extending the interpolation range. -/
def tripod : FiniteState := ⟨[(0,1),(1,1),(2,0)],(0,0),.north⟩

set_option maxHeartbeats 2400000 in
theorem breakpoint : reach tripod.toState 16=15 ∧ white tripod.toState 16=12 := by
  decide +kernel

theorem obstruction
    (h : ∀ f : FiniteState, f.black.Nodup → ∀ n, q*reach f.toState n≤p*n+a*f.black.length+b) :
    15*q≤16*p+3*a+b := by
  have ht := h tripod (by decide) 16
  rw [breakpoint.1,show tripod.black.length=3 from rfl] at ht
  omega

theorem frontier (ha : 8*p+a=6*q) (hb : 3*p+b=4*q) :
    (∀ f : FiniteState, f.black.Nodup → ∀ n,
      q*reach f.toState n≤p*n+a*f.black.length+b) ↔ 3*q≤5*p ∧ 11*p≤7*q := by
  constructor
  · intro h
    have := (force h).2.1
    have := obstruction h
    omega
  · rintro ⟨hp,hd⟩
    apply (affine hp hd a b).mpr
    omega

#print axioms breakpoint
#print axioms obstruction
#print axioms frontier
#print axioms force
#print axioms affine
#print axioms endpoint_price
end LangtonsAnt.Oblique.Clock.Snow.Glaze
