import BasinWingNet
import BasinSprayWindows

/-! Canonical distinct projected black-query lists and axis selection. -/
namespace LangtonsAnt.Basin.Wing
open Tier Spray Oblique.Clock Ripple.Fibre

def unique : List Int → List Int
  | [] => []
  | x::xs => let ys := unique xs; if x∈ys then ys else x::ys

def darkColumns (s : State) (n : Nat) :=
  unique ((Survey.arrivals s s.board n).map Prod.fst)

def darkRows (s : State) (n : Nat) :=
  unique ((Survey.arrivals s s.board n).map Prod.snd)

def projected (s : State) (n i j : Nat) :=
  let d := subPoint (run s j).pos (run s i).pos
  if d.2.natAbs≤d.1.natAbs then (darkColumns s n).length else (darkRows s n).length

variable {s : State} {N i j R a b : Nat} {x : Int}

theorem unique_iff (xs : List Int) : x∈unique xs ↔ x∈xs := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    rw [unique]
    split
    · rename_i hz
      rw [List.mem_cons,←ih]; constructor
      · exact Or.inr
      · rintro (rfl|h) <;> assumption
    · rw [List.mem_cons,List.mem_cons,ih]

theorem unique_nodup (xs : List Int) : (unique xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons z xs ih =>
    rw [unique]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption,ih⟩

theorem unique_le (xs : List Int) : (unique xs).length≤xs.length :=
  (unique_nodup xs).length_le_of_subset (fun _ h => (unique_iff xs).mp h)

theorem mem_darkColumns :
    x∈darkColumns s N ↔ ∃ k, k<N ∧ s.board (run s k).pos=true ∧ (run s k).pos.1=x := by
  rw [darkColumns,unique_iff,List.mem_map]
  constructor
  · rintro ⟨p,hp,hx⟩
    obtain ⟨⟨i,hi,h⟩,hc⟩ := Survey.arrivals_iff.mp hp
    exact ⟨i,hi,by rw [h];exact hc,by rw [h];exact hx⟩
  · rintro ⟨i,hi,hc,hx⟩
    exact ⟨_,drawn s N i hi hc,hx⟩

theorem mem_darkRows :
    x∈darkRows s N ↔ ∃ k, k<N ∧ s.board (run s k).pos=true ∧ (run s k).pos.2=x := by
  rw [darkRows,unique_iff,List.mem_map]
  constructor
  · rintro ⟨p,hp,hx⟩
    obtain ⟨⟨i,hi,h⟩,hc⟩ := Survey.arrivals_iff.mp hp
    exact ⟨i,hi,by rw [h];exact hc,by rw [h];exact hx⟩
  · rintro ⟨i,hi,hc,hx⟩
    exact ⟨_,drawn s N i hi hc,hx⟩

theorem dark_columns (s : State) (N : Nat) : Columns s N (darkColumns s N) :=
  fun i hi hb => mem_darkColumns.mpr ⟨i,hi,hb,rfl⟩

theorem dark_rows (s : State) (N : Nat) : Rows s N (darkRows s N) :=
  fun i hi hb => mem_darkRows.mpr ⟨i,hi,hb,rfl⟩

theorem projected_le (s : State) (N i j : Nat) :
    projected s N i j≤initiallyBlack s N := by
  unfold projected
  dsimp only
  split
  · simpa only [darkColumns,List.length_map,initiallyBlack] using
      unique_le ((Survey.arrivals s s.board N).map Prod.fst)
  · simpa only [darkRows,List.length_map,initiallyBlack] using
      unique_le ((Survey.arrivals s s.board N).map Prod.snd)

end LangtonsAnt.Basin.Wing
