import QuietWidth

/-!
# Before the cache reaches its prescribed width

No eviction is possible on a transition with timestamp below W.
The applicable miss predictor uses the actual t previous reads
when t≤W. A covered a-read seed with a≤W therefore stays quiet
from a until the full-history time W.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Start
open Pigment.Ledger (tape Covered)
open Pigment.Scribe (guess)
open Lexicon (mark)
open Exact (Stored)

variable {s : State} {f : FiniteState} {W t a n : Nat}

theorem includes (s : State) (ht : t≤W) (p : Point) :
    p∈recentCells s W t ↔ p∈recentCells s t t := by
  rw [mem_recentCells,mem_recentCells]
  constructor
  · rintro ⟨i,hi,_,he⟩
    exact ⟨i,hi,by omega,he⟩
  · rintro ⟨i,hi,_,he⟩
    exact ⟨i,hi,by omega,he⟩

theorem bit (s : State) (ht : t≤W) :
    cacheMissBit s W t=cacheMissBit s t t := by
  simp only [cacheMissBit,decide_not,includes s ht]

theorem predict (s : State) (ht : t≤W) :
    guess (tape s t)=readColor s t ↔ cacheMissBit s W t=false := by
  have he := Exact.correct s (Nat.le_refl t)
  rw [←Lexicon.repr,Nat.sub_self,run_zero] at he
  rw [bit s ht,he]

theorem empty (s : State) (ht : t<W) : cacheEviction s W t=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p hp
  obtain ⟨hh,hn⟩ := List.mem_filter.mp hp
  obtain ⟨i,hi,_,he⟩ := (mem_recentCells _ _ _ _).mp (List.mem_filter.mp hh).1
  exact of_decide_eq_true hn ((mem_recentCells _ _ _ _).mpr ⟨i,by omega,by omega,he⟩)

theorem stored (ha : a≤W) (hc : Covered f a) : Stored f.toState W a := by
  intro p hp
  exact (includes _ ha _).mpr (Exact.stored_of_covered hc p hp)

theorem reached (ha : a≤W) (hc : Covered f a) : Stored f.toState W W :=
  Exact.stored_of_covered (hc.mono ha)

theorem free (hW : 0<W) (hc : Covered f a) (hn : a+n≤W) : mark f.toState W a n=0 := by
  apply (Stored.quiet hW (stored (by omega) hc)).mpr
  exact fun i hi => empty _ (by omega)

theorem quiet (hW : 0<W) (ha : a≤W) (hc : Covered f a) :
    mark f.toState W a (W-a)=0 :=
  free hW hc (by omega)

end LangtonsAnt.BlackCountBound.Sluice.Start
