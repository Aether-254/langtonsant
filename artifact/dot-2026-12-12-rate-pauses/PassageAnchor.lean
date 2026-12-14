import AxisTenTransfer
import PassageQuiet

/-!
# Anchoring two charged cut lists at the actual initial head

Here no absence of a stack collision is assumed. Start the cut list
immediately next to the head, even when the first fresh cut lies much
farther out. Every intervening cut is paid at least once. This extra
term will charge the interior traverse between opposite records.
-/
namespace LangtonsAnt.FinitePassage.Span
open EastExcursionReplay

def bill (r : Nat) : Nat := FreshPieces.due r + 4*(r-13)

theorem bill_bound (r : Nat) :
    11*r ≤ bill r + 80 ∧ 7*r ≤ bill r + 28 := by
  have h := FreshPieces.due_bound r
  unfold bill;omega

private theorem extend_cuts {s : State} {i m n : Nat} {Y : Int}
    (he : Y=(run s i).pos.1) (hn : s.pos.1+n≤Y) (hm : m≤n) :
    FreshPieces.total s i Y m+(n-m)≤FreshPieces.total s i Y n := by
  induction n with
  | zero => rw [show m=0 by omega];omega
  | succ n ih =>
    by_cases h : m≤n
    · specialize ih (by omega) h
      have hw : (run s 0).pos.1<Y-n := by rw [run_zero];omega
      obtain ⟨e,_,hk,hc,_⟩ := FreshPieces.entry (N:=i) (X:=Y-n)
        (by omega) (Nat.zero_le i) hw
      have hp := List.length_pos_of_mem
        (mem_eastEntries.mpr (show e<i ∧ Crossing (Y-n) s e from ⟨by omega,hc⟩))
      rw [FreshPieces.total];omega
    · rw [show m=n+1 by omega];omega

private theorem slots {s : State} {i N : Nat} (hi : i≤N) (Y : Int) (n : Nat) :
    ∃ xs : List Int, xs.Nodup ∧ (∀ X∈xs, Y-n<X) ∧
      FreshPieces.total s i Y n≤total s N xs := by
  induction n with
  | zero => exact ⟨[],by simp,by simp,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨xs,hx,hb,hc⟩ := ih
    have hlen (X : Int) (k : Nat) :
        (stack X s k).length=(eastEntries X s k).length := by
      induction k with
      | zero => simp [stack,eastEntries]
      | succ k ih =>
        simp only [eastEntries] at ih
        by_cases h : (run s k).pos.1<X ∧ X≤(run s (k+1)).pos.1 <;>
          simp [-run_succ,stack,eastEntries,List.range_succ,List.filter_append,ih,h]
    refine ⟨(Y-n)::xs,List.nodup_cons.mpr ⟨fun h => Int.lt_irrefl _ (hb _ h),hx⟩,?_,?_⟩
    · intro X h
      rcases List.mem_cons.mp h with rfl|h
      · omega
      have := hb X h;omega
    · have he := stack_mono s (Y-n) hi
      rw [FreshPieces.total,←hlen]
      simp only [total,List.map_cons,List.sum_cons] at hc ⊢
      omega

/-- Counts at the common horizon N need not stop at a record time i.
The extension inside the old enclosure costs one entry per column. -/
theorem anchored {s : State} {b : Int} {i N : Nat} (h : FreshSide s (b+1))
    (hi : i≤N) (hr : b<(run s i).pos.1) :
    ∃ xs : List Int, xs.Nodup ∧ (∀ X∈xs, s.pos.1+1≤X) ∧
      bill ((run s i).pos.1-b).toNat + (b-s.pos.1).toNat ≤ total s N xs := by
  let Y := (run s i).pos.1
  let m := (Y-b).toNat
  let n := (Y-s.pos.1).toNat
  have h0 := h.west
  have hm : b+m=Y := by unfold m Y;omega
  have hn : s.pos.1+n=Y := by unfold n Y;omega
  have ht := FreshPieces.Tenth.fresh_total (N:=i) (n:=m) h0 h.white
    (show Y=(run s i).pos.1 from rfl) (by omega)
  have he := extend_cuts (s:=s) (i:=i) (Y:=Y) (n:=n) (m:=m) rfl
    (Int.le_of_eq hn) (by omega)
  obtain ⟨xs,hx,ha,hb⟩ := slots (s:=s) hi Y n
  refine ⟨xs,hx,fun X hX => by have := ha X hX;omega,?_⟩
  change bill m+_≤_
  unfold bill
  omega

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.bill_bound
#print axioms LangtonsAnt.FinitePassage.Span.anchored
