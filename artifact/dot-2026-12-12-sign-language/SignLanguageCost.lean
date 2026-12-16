import SignLanguageFuture

/-!
# Occupation before translation

Distinct cuts before translation have different full read futures.
Consequently one orbit uses at most the language size in each slice.
No finite-support hypothesis is needed for this injection.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge.Language
open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active Bilateral.Active.Focus
open Pigment BlackCountBound
open BlackCountBound.Lexicon (count)

variable {s t : State} {M N T n a b : Nat} {w u : List Bool}

def Before (s : State) (l : List Nat) := ∀ i∈l, ¬Translates s i

theorem before (hm : ¬Moves s) (l : List Nat) : Before s l :=
  fun i _ ht => hm ⟨i,ht⟩

theorem unique {l : List Nat} (hl : l.Nodup) (hb : Before s l)
    (hh : ∀ i∈l, Soon (run s i) M) :
    (l.map (fun i => Ledger.tape (run s i) M)).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ hl
  intro i j hi hj hn he
  by_cases hlt : i<j
  · obtain ⟨v,hv,ht⟩ := (tape_code M).collision (hh i hi) (hh j hj) he hlt
    exact hb i hi ⟨_,v,by omega,hv,ht⟩
  obtain ⟨v,hv,ht⟩ := (tape_code M).collision (hh j hj) (hh i hi)
    (Eq.symm he) (by omega : j<i)
  exact hb j hj ⟨_,v,by omega,hv,ht⟩

theorem charge {l : List Nat} (hl : l.Nodup) (hb : Before s l)
    (hh : ∀ i∈l, Soon (run s i) M) : l.length≤count M := by
  have hs : l.map (fun i => Ledger.tape (run s i) M) ⊆ Prism.tree M := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    exact listed _ _
  have hu := (unique hl hb hh).length_le_of_subset hs
  rwa [List.length_map] at hu

theorem slice_charge (h : N≤M) {l : List Nat} (hl : l.Nodup) (hb : Before s l)
    (hh : ∀ i∈l, Slice (run s i) N M) : l.length≤count M-count N := by
  have hs : l.map (fun i => Ledger.tape (run s i) M) ⊆ stratum N M := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    exact (stratum_iff h).mpr ⟨_,hh i hi,rfl⟩
  have hu := (unique hl hb (fun i hi => (hh i hi).1)).length_le_of_subset hs
  rwa [List.length_map,size h] at hu

theorem often (s : State) (M : Nat) :
    Often (fun t => Soon t M) s ↔ Many (fun t => Soon t M) s (count M) := by
  constructor
  · intro hh
    obtain ⟨l,hl,hc,he⟩ := hh.list (count M+1)
    exact ⟨l,hl,hc,by omega⟩
  rintro ⟨l,hl,hc,hk⟩
  apply Classical.byContradiction
  intro hn
  have hb : Before s l := fun i hi ht => hn ((tape_code M).often (hc i hi) ht)
  exact Nat.not_le_of_lt hk (charge hl hb hc)

end LangtonsAnt.SignTrace.Grid.Local.Bridge.Language
