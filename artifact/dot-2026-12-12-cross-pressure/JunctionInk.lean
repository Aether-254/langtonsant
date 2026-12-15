import JunctionTotal
import CrossTen

/-!
# Paying for coordinate spans with distinct query sites

Only initially black sites actually queried, and sites queried
outside the cross, are billed. Count overlaps once. The initial
board may be infinite.
-/

namespace LangtonsAnt.RangePower.Junction
open Mouth (times)
open Mouth.Pocket (paid)
open Mouth.Pocket.Ten (full_span)
open Mouth.Pocket.Ten.Track (seen_mem seen_nodup)
noncomputable section
open scoped Classical

def Ticket (X Y : Int) (W : Nat) (s : State) (n : Nat) (A : List Point) : Prop :=
  ∀ i, i<n → (out X Y W (run s i).pos ∨ s.board (run s i).pos=true) → (run s i).pos∈A

def Ink (X Y : Int) (W : Nat) (s : State) (n : Nat) (A : List Point) : Prop :=
  ∀ i, i<n → ¬out X Y W (run s i).pos → s.board (run s i).pos=true → (run s i).pos∈A

def debit (X Y : Int) (W : Nat) (s : State) (n : Nat) :=
  (sites s n).filter (fun p => decide (out X Y W p ∨ s.board p=true))

def extentFee (W r : Nat) := 20*(r+W)+42

variable {X Y : Int} {W n i j : Nat} {s : State} {A : List Point}

theorem ticket (X Y : Int) (W : Nat) (s : State) (n : Nat) :
    Ticket X Y W s n (debit X Y W s n) := by
  intro i hi hp
  exact List.mem_filter.mpr ⟨seen_mem.mpr ⟨_,hi,rfl⟩,decide_eq_true hp⟩

theorem Ticket.rotate (h : Ticket X Y W s n A) :
    Ticket (1-Y-W) X W (rotateState .west s) n (A.map (rotatePoint .west)) := by
  intro i hi hp
  rw [rotate_run] at hp ⊢
  refine List.mem_map.mpr ⟨_,h i hi ?_,rfl⟩
  simp only [out,stripe,rotateState,rotatePoint,inverseRotation,Int.neg_neg] at hp ⊢
  rcases hp with hd|he
  · exact Or.inl (by omega)
  · exact Or.inr he

theorem Ticket.axis (h : Ticket X Y W s n A) (hw : W≤10) (hi : i≤n) (hj : j≤n) :
    (run s i).pos.2 < (run s j).pos.2 + extentFee W A.length := by
  let strip := (List.range W).map (fun t : Nat => Y+t)
  let rows := A.map Prod.snd ++ strip
  have hl : rows.length=A.length+W := by simp [rows,strip]
  have hp : ∀ t, t<n → (run s t).pos.2≠s.pos.2 → paid X 10 s t → (run s t).pos.2∈rows := by
    intro t ht _ hb
    apply List.mem_append.mpr
    by_cases hy : stripe Y W (run s t).pos.2
    · right
      unfold stripe at hy
      exact List.mem_map.mpr ⟨((run s t).pos.2-Y).toNat,List.mem_range.mpr (by omega),by omega⟩
    left
    refine List.mem_map.mpr ⟨_,h t ht ?_,rfl⟩
    unfold paid Mouth.Local.beyond at hb
    unfold out stripe
    unfold stripe at hy
    rcases hb with hd|he
    · exact Or.inl (by omega)
    · exact Or.inr he
  have := full_span hp hi hj
  rw [hl] at this
  unfold extentFee;omega

theorem Ticket.spans (h : Ticket X Y W s n A) (hw : W≤10) :
    Spans s n (extentFee W A.length) := by
  intro i hi j hj
  have hx := h.rotate.axis hw hi hj
  rw [rotate_run,rotate_run,List.length_map] at hx
  exact ⟨hx,h.axis hw hi hj⟩

theorem debit_le (h : Ticket X Y W s n A) : (debit X Y W s n).length ≤ A.length := by
  have hd : (debit X Y W s n).Nodup := (seen_nodup _ _).sublist List.filter_sublist
  apply hd.length_le_of_subset
  intro p hp
  obtain ⟨hm,he⟩ := List.mem_filter.mp hp
  obtain ⟨i,hi,hp'⟩ := seen_mem.mp hm
  change (run s i).pos=p at hp'
  subst p
  exact h i hi (of_decide_eq_true he)

theorem ink_bound (h : Ink X Y W s n A) :
    (debit X Y W s n).length ≤ A.length + leaks X Y W s n := by
  let L := (times (out X Y W) s n).map (fun i => (run s i).pos)
  have ht : Ticket X Y W s n (A++L) := by
    intro i hi hp
    apply List.mem_append.mpr
    by_cases he : out X Y W (run s i).pos
    · right
      exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,
        @decide_eq_true _ (Classical.propDecidable _) he⟩,rfl⟩
    exact Or.inl (h i hi he (hp.resolve_left he))
  have hh := debit_le ht
  rw [List.length_append,show L.length=leaks X Y W s n by unfold L;rw [List.length_map];rfl] at hh
  exact hh

theorem mixed (X Y : Int) (s : State) (n : Nat) (hw : W≤10) :
    n ≤ priceSpan W (extentFee W (debit X Y W s n).length) (leaks X Y W s n) :=
  duration X Y W ((ticket X Y W s n).spans hw)

end
end LangtonsAnt.RangePower.Junction
