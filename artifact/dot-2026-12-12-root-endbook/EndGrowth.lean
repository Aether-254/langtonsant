import EndPanel
import PeriodicGrowthResidue

/-!
# Net black gain using only the queried support

The black count is localized to a duplicate-free cover. It is
finite even on a board with infinitely many black cells. Its
change equals the signed right-minus-left read balance.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook.Endpoints
open Picket.Time (Covers)
open Mouth.Pocket.Ten (trace)

variable {s : State} {A : List Point} {n : Nat}

theorem head (s : State) (p : Point) (A : List Point) :
    (panel s (p::A) true).length =
      (panel s A true).length + if s.board p then 1 else 0 := by
  cases h : s.board p <;> simp [panel,h]

theorem absent (hp : s.pos∉A) :
    (panel (step s) A true).length=(panel s A true).length := by
  induction A with
  | nil => rfl
  | cons p A ih =>
    have hq : p≠s.pos := by intro h; subst p;exact hp List.mem_cons_self
    have ha : s.pos∉A := fun h => hp (List.mem_cons_of_mem _ h)
    have he : (step s).board p=s.board p := by simp only [step,flip,ite_eq_right hq]
    rw [head,head,ih ha,he]

theorem one (hd : A.Nodup) (hp : s.pos∈A) :
    ((panel (step s) A true).length : Int) =
      (panel s A true).length + turnSign (s.board s.pos) := by
  induction A with
  | nil => contradiction
  | cons p A ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp hd
    rw [head,head]
    by_cases he : p=s.pos
    · subst p
      rw [absent hn]
      have ht : (step s).board s.pos = !(s.board s.pos) := by simp [step,flip]
      rw [ht]
      cases h : s.board s.pos <;> simp [turnSign] <;> omega
    · have ht : (step s).board p=s.board p := by simp only [step,flip,ite_eq_right he]
      have := ih hl ((List.mem_cons.mp hp).resolve_left (Ne.symm he))
      rw [ht]
      omega

theorem growth_step (s : State) (n : Nat) :
    wordGrowthInt (n+1) (readColor s) =
      wordGrowthInt n (readColor s) + turnSign ((run s n).board (run s n).pos) := by
  change wordGrowthInt (n+1) (readColor s) =
    wordGrowthInt n (readColor s) + turnSign (readColor s n)
  cases h : readColor s n <;>
    simp [wordGrowthInt,rightCount,leftCount,List.range_succ,h,turnSign] <;> omega

theorem growth (h : Covers s n A) (hd : A.Nodup) :
    ((panel (run s n) A true).length : Int) - (panel s A true).length =
      wordGrowthInt n (readColor s) := by
  induction n with
  | zero => simp [wordGrowthInt,rightCount,leftCount]
  | succ n ih =>
    have hi := ih (fun i hu => h i (by omega))
    have he := one (s:=run s n) hd (h n (Nat.lt_succ_self n))
    rw [run_succ,growth_step]
    omega

theorem parity (s : State) (n : Nat) :
    wordGrowthInt n (readColor s)%2=(n:Int)%2 := by
  have := rightCount_add_leftCount n (readColor s)
  unfold wordGrowthInt
  omega

theorem partition (s : State) (A : List Point) :
    (panel s A false).length+(panel s A true).length=A.length := by
  unfold panel
  induction A with
  | nil => rfl
  | cons p A ih =>
    simp at ih
    cases h : s.board p <;> simp [h] <;> omega

end LangtonsAnt.RangePower.Root.TraceBook.Endpoints
