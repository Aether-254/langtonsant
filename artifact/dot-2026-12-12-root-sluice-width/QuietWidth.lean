import QuietLagPrice

/-!
# Exact numerator-offset tradeoff within the residue

For any h between 0 and W mod 4 inclusive, the least positive
d making floor((n−h)/d) ≤ M+E on every tested window is
Q(W)+1−h. The subtraction n−h is saturated at zero. A single
finite quiet witness of length Q(W) proves necessity for every
one of these offsets.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Width
open Exact (Q)
open Lag (round)

def Tilt (W h d : Nat) :=
  ∀ s : State, ∀ a, round W≤a → ∀ n,
    (((n-h)/d : Nat) : Int) ≤ missCount s W a n+evictionCount s W a n

variable {W h d a n : Nat}

theorem gain (hh : h≤W%4) :
    Exact.price W-h=Exact.price (round W)+(W%4-h) ∧ 0<Exact.price W-h := by
  have ht := price W
  have hp : 0<Exact.price (round W) := Nat.succ_pos _
  omega

theorem sufficient (hW : 0<W) (hh : h≤W%4) (hd : Exact.price W-h≤d) :
    Tilt W h d := by
  intro s a ha n
  obtain ⟨hi,hp⟩ := gain hh
  have he : Exact.price W-h+h=Exact.price (round W)+W%4 := by omega
  have hu := slide (n:=n) hh he (Nat.succ_pos _)
  have hv : (n-h)/d≤(n-h)/(Exact.price W-h) := Nat.div_le_div_left hd hp
  exact Int.le_trans (Int.ofNat_le.mpr (Nat.le_trans hv hu)) (same_window s hW ha n)

theorem necessary_offset (hW : 0<W) (hd : 0<d) (ht : Tilt W h d) :
    Exact.price W-h≤d := by
  have hv := Lag.clip W
  obtain ⟨f,_,_,_,_,_,_,hz,_⟩ := Exact.witness hW
  have ha := ht f.toState W (by omega) (Q W)
  rw [←Lexicon.events,hz] at ha
  have hl := (Nat.div_lt_iff_lt_mul hd).mp (by omega : (Q W-h)/d < 1)
  rw [Nat.one_mul] at hl
  unfold Exact.price
  omega

theorem optimal (hW : 0<W) (hh : h≤W%4) (hd : 0<d) :
    Tilt W h d ↔ Exact.price W-h≤d :=
  ⟨necessary_offset hW hd,sufficient hW hh⟩

theorem frontier (hW : 0<W) (hh : h≤W%4) :
    Tilt W h (Exact.price W-h) ∧
      ∀ d, 0<d → d<Exact.price W-h → ¬Tilt W h d := by
  refine ⟨sufficient hW hh (Nat.le_refl _),?_⟩
  intro d hd hu ht
  exact Nat.not_lt_of_ge (necessary_offset hW hd ht) hu

theorem all_shallow (hW : 0<W) (hu : W<4) (hh : h≤W) (hd : 0<d) :
    Tilt W h d ↔ W+1-h≤d := by
  rw [optimal hW (by omega) hd,Exact.price,small hu]

end LangtonsAnt.BlackCountBound.Sluice.Width
