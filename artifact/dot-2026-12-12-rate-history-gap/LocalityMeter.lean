import LocalityFault
import NoisyRound

/-!
# Charging each rejected interval against observed errors and two lamps
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality

open Noisy Cost Wheel Wheel.Focus

/-- Accumulated discrepancies and the number of visible parity lanes.
The rank is counted at the first departure *not* in the prefix. -/
def meter (s : State) (p : Box) (U t : Nat) (w : Nat → Bool) (n : Nat) :=
  errors s p w t n+rank s p U (t+n)

variable {s : State} {p : Box} {w : Nat → Bool} {v : Point} {T U P t i j n : Nat}

theorem meter_mono (s : State) (p : Box) (U t : Nat) (w : Nat → Bool)
    (h : i≤j) : meter s p U t w i≤meter s p U t w j :=
  Nat.add_le_add (mismatch_mono _ _ h) (rank_mono _ _ _ (by omega))

theorem meter_cap (s : State) (p : Box) (U t : Nat) (w : Nat → Bool) (n : Nat) :
    meter s p U t w n≤errors s p w t n+2 :=
  Nat.add_le_add_left (rank_bound _ _ _ _) _

theorem exact_interval (h : errors s p w t i=errors s p w t (i+n)) :
    Reads s p (t+i) (slide w i) n := by
  unfold errors mismatch at h
  rw [marks_add] at h
  have he : marks (fun j => w (i+j) != bit s p (t+(i+j))) n=0 := by
    exact Nat.add_left_cancel (h.trans (Nat.add_zero _).symm).symm
  unfold marks at he
  rw [List.length_eq_zero_iff,List.filter_eq_nil_iff] at he
  intro j hj
  have hg := he j (List.mem_range.mpr hj)
  rw [slide,Nat.add_assoc]
  exact Eq.symm (Classical.byContradiction (fun e => hg (bne_iff_ne.mpr e)))

theorem unchanged (hh : StandardHighwayFrom s T v) (hl : Locked s (anchor s) U P)
    (ht : U≤t+i) (h : meter s p U t w i=meter s p U t w (i+n)) :
    Allowed w i n := by
  have hr := rank_mono s p U (show t+i≤t+(i+n) by omega)
  have he : errors s p w t i≤errors s p w t (i+n) := mismatch_mono _ _ (by omega)
  unfold meter at h
  have ha := exact_interval (s:=s) (p:=p) (t:=t) (w:=w) (i:=i) (n:=n) (by omega)
  obtain ⟨u,hu,hb⟩ := stable (p:=p) (n:=n) hl ht (by rw [Nat.add_assoc];omega)
  exact ⟨u,(standard hh).mp hu,fun j hj => (ha j hj).symm.trans (hb j hj)⟩

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.meter_mono
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.meter_cap
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.exact_interval
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.unchanged
