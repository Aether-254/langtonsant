import FoldWitness

/-!
# Two literal finite triggers and their entire schedule

At a fresh cut count the east arrivals, starting with the first
one at height Y. The nine- and sixteen-height lists are *additional*
heights, relative to Y. No hypothesis about the western board or
future motion is used. Whichever trigger occurs, every future cut
alternates these two ordered entry lists with delays 2 and 102.
These are not typical delays: they are the exact last-arrival times.
-/

namespace LangtonsAnt.FreshPieces.Fold.Sample

variable {s : State} {X Y : Int} {l : List Int} {t u T P : Nat} {v : Point}

theorem forced (h : Snapshot s X Y l t) (hl : l=early ∨ l=late) :
    HighwayFrom s t 104 (2,2) ∧ NoShorter s 104 := by
  obtain ⟨ht,hm,_⟩ := data hl
  have hr := h.reference (test_settled ht (by omega)) (test_survives ht)
  exact ⟨(h.trigger ht).2,hr.noShorter_iff.mpr hm⟩

theorem all_shifts (h : Snapshot s X Y l t) (hl : l=early ∨ l=late)
    (hT : t≤T) (hp : 0<P) :
    HighwayFrom s T P v ↔ Multiple (2,2) 104 v P := by
  obtain ⟨ht,hm,_⟩ := data hl
  rw [(h.trigger ht).1.all_translations ht hT hp,primitive_tests ht hm]

theorem all_hits (h : Snapshot s X Y l t) (hl : l=early ∨ l=late) :
    detects s X v P u=true ↔ u=t ∧ Multiple (2,2) 104 v P := by
  obtain ⟨ht,hm,_⟩ := data hl
  rw [←primitive_tests ht hm]
  constructor
  · intro hg
    have he := detects_unique h.before h.white hg (h.detects ht)
    have hh := (detects_iff.mp hg).2.2
    rw [he,h.observed] at hh
    exact ⟨he,hh⟩
  rintro ⟨rfl,hg⟩
  exact h.detects hg

private theorem same_phase (h : Snapshot s X Y l t) (hl : l=early ∨ l=late) (k : Nat) :
    Complete s (X+k*2) (Y+k*2) l (t+104*k) := by
  have ht := (data hl).1
  exact (h.trigger ht).1.repeat (test_route ht) k

private theorem successor {r : List Int} {q : Nat}
    (h : Complete s X Y l t) (ht : test v P l=true)
    (hh : advance P l=r ∧ rise P l=1 ∧ delay P l=q) :
    Complete s (X+1) (Y+1) r (t+q) := by
  have hg := h.snapshot.future ht 1
  simp only [winding,climb,elapsed,hh.1,hh.2.1,hh.2.2,Int.zero_add,Nat.zero_add] at hg
  exact hg

theorem early_schedule (h : Snapshot s X Y early t) (k : Nat) :
    Complete s (X+k*2) (Y+k*2) early (t+104*k) ∧
    Complete s (X+k*2+1) (Y+k*2+1) late (t+104*k+2) := by
  have hc := same_phase h (.inl rfl) k
  exact ⟨hc,successor hc first.1 first.2⟩

theorem late_schedule (h : Snapshot s X Y late t) (k : Nat) :
    Complete s (X+k*2) (Y+k*2) late (t+104*k) ∧
    Complete s (X+k*2+1) (Y+k*2+1) early (t+104*k+102) := by
  have hc := same_phase h (.inr rfl) k
  exact ⟨hc,successor hc second.1 second.2⟩

#print axioms forced
#print axioms all_shifts
#print axioms all_hits
#print axioms early_schedule
#print axioms late_schedule

end LangtonsAnt.FreshPieces.Fold.Sample
