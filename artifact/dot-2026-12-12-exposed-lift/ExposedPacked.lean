import ExposedFrontier
import SubbandMask

/-!
# Packed, stride-15 frontier codebook

This is the little-endian representation used by Subband.Mask.  The
codebook is duplicate-free and contains the measured column at every
strictly western checkpoint of the exposed episode.
-/
namespace LangtonsAnt.ExposedColumn.Lift
open WhiteBarrier.RecordCorner

def pack : List Bool → Nat
  | [] => 0
  | b::bs => 2 * pack bs + (if b then 1 else 0)

def codes14 := frontier14.map pack

private theorem length_paths {k i : Nat} {d : Int} {l : List Bool}
    (h : l ∈ paths k i d) : l.length = k := by
  induction k generalizing i d l with
  | zero => rw [paths] at h;split at h <;> simp_all
  | succ k ih =>
    rw [paths] at h
    split at h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨_,ht,rfl⟩ := List.mem_map.mp h
        rw [List.length_cons,ih ht]
      · obtain ⟨_,ht,rfl⟩ := List.mem_map.mp h
        rw [List.length_cons,ih ht]
    · contradiction

theorem frontier14_width {l : List Bool} (h : l ∈ frontier14) : l.length = 15 := by
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
  have hm : l ∈ language 6 := List.mem_of_mem_erase hl
  rw [List.length_cons,List.length_cons,length_paths hm]

theorem pack_unique {a b : List Bool} (hw : a.length=b.length) (he : pack a=pack b) : a=b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons a as ih =>
    cases b with
    | nil => simp at hw
    | cons b bs =>
      rw [List.length_cons,List.length_cons] at hw
      rw [pack,pack] at he
      have ht : pack as = pack bs := by split at he <;> split at he <;> omega
      have hb : a=b := by cases a <;> cases b <;> simp_all
      rw [hb,ih (by omega) ht]

theorem codes14_size : codes14.length = 428 := by
  rw [codes14,List.length_map,frontier14_size]

theorem codes14_nodup : codes14.Nodup := by
  rw [codes14,List.Nodup,List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ frontier14_nodup
  intro a b ha hb hn he
  exact hn (pack_unique ((frontier14_width ha).trans (frontier14_width hb).symm) he)

theorem pack_bit (l : List Bool) (i : Nat) :
    (pack l).testBit i = l[i]?.getD false := by
  induction l generalizing i with
  | nil => simp [pack]
  | cons b l ih =>
    cases i with
    | zero =>
      rw [pack,Nat.testBit_zero]
      cases b <;> simp <;> omega
    | succ i =>
      rw [pack,Nat.testBit_succ,show (2*pack l + if b then 1 else 0)/2 = pack l by
        split <;> omega,ih,List.getElem?_cons_succ]

theorem pack_segment (X B : Int) (a : Board) (i k j : Nat) :
    (pack (segment X B a i k)).testBit j =
      (decide (j<k) && a (site X B (i+j))) := by
  induction k generalizing i j with
  | zero => simp [segment,pack]
  | succ k ih =>
    rw [segment]
    cases j with
    | zero => rw [pack_bit];simp
    | succ j =>
      rw [pack,Nat.testBit_succ]
      rw [show (2 * pack (segment X B a (i+1) k) +
        if a (site X B i) then 1 else 0)/2 =
          pack (segment X B a (i+1) k) by split <;> omega,ih]
      simp only [Nat.succ_lt_succ_iff,show i+1+j=i+j.succ by omega]

theorem pack_mask {a : Board} {b : Nat} {X B : Int} {m : Nat}
    (h : Subband.Mask (2*m+1) X B a b) :
    pack (column X B m a) = b % (2^(2*m+1)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [column,pack_segment,Nat.zero_add,Nat.testBit_mod_two_pow]
  by_cases hj : j<2*m+1
  · have hw : weight (site X B j) = B+j := by unfold weight site;simp;omega
    rw [h _ (by simp [site]) (by omega) (by omega),hw]
    simp [site,show (B+(j:Int)-B).toNat=j by omega]
  · simp [hj]

variable {s : State} {X B : Int} {n : Nat}

/-- Test the active stride-15 column.  The suffix above bit 14 is
unconstrained by this statement and is not required to be zero. -/
theorem packed14 (g : Guard s X B n) (hx : s.pos.1<X-10)
    (hw : ∀ p : Point, Nested.zone 10 X B p → s.board p=false)
    (hb : ∀ j, j≤n → X-11 ≤ (run s j).pos.1 → B ≤ weight (run s j).pos)
    (hr : ∀ t, t≤n → (run s t).pos.1=X → weight (run s t).pos ≤ B+14)
    (hf : Fresh X B 7 s.board) (he : (run s n).pos.1<X)
    {b : Nat} (hmask : Subband.Mask 15 X B (run s n).board b) :
    b % 32768 ∈ codes14 := by
  exact List.mem_map.mpr ⟨_,endpoint14 g hx hw hb hr hf he,pack_mask (m:=7) hmask⟩

/-- Shift a larger cut to the exposed column before testing. -/
theorem suffix14 (g : Guard s X B n) (hx : s.pos.1<X-10)
    (hw : ∀ p : Point, Nested.zone 10 X B p → s.board p=false)
    (hb : ∀ j, j≤n → X-11 ≤ (run s j).pos.1 → B ≤ weight (run s j).pos)
    (hr : ∀ t, t≤n → (run s t).pos.1=X → weight (run s t).pos ≤ B+14)
    (hf : Fresh X B 7 s.board) (he : (run s n).pos.1<X)
    {b : Nat} {Z : Int} (hmask : Subband.Mask 15 Z B (run s n).board b) (hz : Z ≤ X) :
    (b >>> (15*(X-Z).toNat)) % 32768 ∈ codes14 :=
  packed14 g hx hw hb hr hf he (hmask.shift hz)

#print axioms codes14_size
#print axioms codes14_nodup
#print axioms pack_mask
#print axioms packed14
#print axioms suffix14

end LangtonsAnt.ExposedColumn.Lift

