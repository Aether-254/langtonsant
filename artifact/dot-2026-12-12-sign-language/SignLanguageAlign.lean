import SignLanguageBase

/-!
# Complete tapes preserve first-use horizons

This uses the earliest visit, not the last return. Normalization aligns
the two initial poses. For any states with identical infinite reads,
their normalized future-active black sets agree and every Soon predicate
agrees. Unvisited colors need not agree.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge.Language
open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active Bilateral.Active.Focus
open Pigment BlackCountBound
open BlackCountBound.Lexicon (count)

variable {s t : State} {M N T n a b : Nat} {w u : List Bool}

def Match (s t : State) := ∀ i, readColor s i=readColor t i

theorem Match.symm (h : Match s t) : Match t s := fun i => (h i).symm

theorem Match.normal (h : Match s t) : Match (Focus.north s) (Focus.north t) := by
  intro i
  simp only [Focus.north,normalize_readColor,h i]

theorem Match.path (h : Match s t) (k : Nat) :
    (run (Focus.north s) k).pos=(run (Focus.north t) k).pos :=
  (prefix_pose ((north_zero s).1.trans (north_zero t).1.symm)
    ((north_zero s).2.trans (north_zero t).2.symm)
    (fun i _ => h.normal i) k (Nat.le_refl _)).1

theorem active_transfer {p : Point} (h : Match s t)
    (hp : ∀ i, (run s i).pos=(run t i).pos) (hu : Used s p) : Used t p := by
  obtain ⟨k,hk,hh⟩ := exists_first_nat (fun i => (run s i).pos=p) hu.1
  have ht : (run t k).pos=p := (hp k).symm.trans hk
  have hs : p∉Trim.visits s k := by
    intro he
    obtain ⟨i,hi,hm⟩ := visit_iff.mp he
    exact hh i hi hm
  have hx : p∉Trim.visits t k := by
    intro he
    obtain ⟨i,hi,hm⟩ := visit_iff.mp he
    exact hh i hi ((hp i).trans hm)
  have hy := h k
  rw [readColor,readColor,hk,ht,unchanged hs,unchanged hx] at hy
  exact ⟨⟨k,ht⟩,hy.symm.trans hu.2⟩

theorem Match.active (h : Match s t) (p : Point) :
    Used (Focus.north s) p ↔ Used (Focus.north t) p :=
  ⟨active_transfer h.normal h.path,active_transfer h.symm.normal h.symm.path⟩

theorem Match.transfer (h : Match s t) (ht : Soon t N) : Soon s N := by
  intro p hu
  obtain ⟨k,hk⟩ := hu.1
  rw [at_step] at hk
  rw [←hk] at hu ⊢
  have hv := (h.active _).mp ((Focus.active s _).mpr hu)
  obtain ⟨j,hj,he⟩ := visit_iff.mp (ht.north _ hv)
  apply visit_iff.mpr
  exact ⟨j,hj,by rw [at_step s j,h.path j,he]⟩

theorem Match.same (h : Match s t) : Soon s N ↔ Soon t N :=
  ⟨h.symm.transfer,h.transfer⟩

theorem predict_iff : Soon s N ↔ Match s (base (Ledger.tape s N)) :=
  ⟨predicted,fun h => h.transfer (soon (listed s N))⟩

theorem shared (hs : Soon s M) (ht : Soon t M) (he : Ledger.tape s M=Ledger.tape t M) :
    Soon s N ↔ Soon t N := Match.same (reads hs ht he)

end LangtonsAnt.SignTrace.Grid.Local.Bridge.Language
