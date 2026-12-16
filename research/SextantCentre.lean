import SextantOrbit
import EdgeSlots

namespace LangtonsAnt.Oblique.Flow.Sextant
open DiagonalStrip EastExcursionReplay Roof

def rate (k : Nat) := if k=3 then 52 else costAt k

theorem costs : (List.range 7).map rate = [3,10,29,52,15,6,1] := by decide +kernel

variable {C : Credit} {s : State} {A B X Y : Int}

theorem Book.quotas (hc : Book C) (w : Sill s A B Y) (hb : Budgets)
    (hl : A+7 ≤ X) (hr : X+7 ≤ B) : Quotas s X Y rate := by
  intro n k hk
  by_cases he : k=3
  · subst k
    apply bucket_le
    intro i hi hh
    obtain ⟨hx,hm,_⟩ := crossing_source hi
    have ht : (run s (i+1)).pos.1=X := by rw [hm];simp only [move];omega
    have hw : weight (run s (i+1)).pos+6=Y+1+14 := by
      rw [hm];simp only [move,weight] at hh ⊢;omega
    have hf := w.band.top (d:=6) (p:=(run s (i+1)).pos)
      (by omega) (by omega) (by omega)
    have hback : move (run s (i+1)).pos .west = (run s i).pos := by
      rw [hm];simp [move]
    have := w.axis
    have h := hc.edge hf (by omega) n
    rw [hback,symmetric] at h
    exact h
  rw [rate,ite_eq_right he]
  exact w.bucket_bound hb hl hr n hk

theorem Book.crossings (hc : Book C) (w : Sill s A B Y) (hb : Budgets)
    (hl : A+7 ≤ X) (hr : X+7 ≤ B) (n : Nat) :
    (eastEntries X s n).length ≤ 116 := by
  have h := w.total hl hr (hc.quotas w hb hl hr) n
  rw [costs] at h
  exact h

#print axioms Book.quotas
#print axioms Book.crossings
end LangtonsAnt.Oblique.Flow.Sextant
