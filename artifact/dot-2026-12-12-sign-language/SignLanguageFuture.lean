import SignLanguageSlice

/-!
# Counting full read streams, not ambient boards

Each enumerated state is finite and starts at the origin facing north.
Identical read streams determine all poses in this normalized frame.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge.Language
open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active Bilateral.Active.Focus
open Pigment BlackCountBound
open BlackCountBound.Lexicon (count)

variable {s t : State} {M N T n a b : Nat} {w u : List Bool}

def futures (L : List (List Bool)) := L.map (fun w => readColor (base w))

theorem separate {L : List (List Bool)} (hl : L.Nodup) (hs : L⊆Prism.tree M) :
    (futures L).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ hl
  intro x y hx hy hn he
  have ht : Ledger.tape (base x) M=Ledger.tape (base y) M :=
    Ledger.tape_eq.mpr fun i _ => congrFun he i
  rw [(build (hs hx)).1,(build (hs hy)).1] at ht
  exact hn ht

theorem total (M : Nat) :
    (futures (Prism.tree M)).Nodup ∧ (futures (Prism.tree M)).length=count M ∧
    ∀ x, x∈futures (Prism.tree M) ↔ ∃ s, Soon s M ∧ readColor s=x := by
  refine ⟨separate (Prism.unique M) (List.Subset.refl _),List.length_map _,?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    exact ⟨_,soon hw,rfl⟩
  rintro ⟨s,hs,rfl⟩
  exact List.mem_map.mpr ⟨_,listed s M,(funext (predicted hs)).symm⟩

theorem full (h : N≤M) :
    (futures (stratum N M)).Nodup ∧
    (futures (stratum N M)).length=count M-count N ∧
    ∀ x, x∈futures (stratum N M) ↔ ∃ s, Slice s N M ∧ readColor s=x := by
  refine ⟨separate (M:=M) (stratum_nodup _ _) (fun {_} hx => (stratum_mem.mp hx).1),
    by rw [futures,List.length_map,size h],?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    exact ⟨_,(canonical h (stratum_mem.mp hw).1).mp hw,rfl⟩
  rintro ⟨s,hs,rfl⟩
  exact List.mem_map.mpr ⟨_,(stratum_iff h).mpr ⟨s,hs,rfl⟩,(funext (predicted hs.1)).symm⟩

theorem normalized (h : Match s t) (i : Nat) :
    (run (Focus.north s) i).pos=(run (Focus.north t) i).pos ∧
    (run (Focus.north s) i).dir=(run (Focus.north t) i).dir :=
  prefix_pose ((north_zero s).1.trans (north_zero t).1.symm)
    ((north_zero s).2.trans (north_zero t).2.symm)
    (fun k _ => h.normal k) i (Nat.le_refl _)

end LangtonsAnt.SignTrace.Grid.Local.Bridge.Language
