import SignLanguageAlign

/-!
# One canonical extension per physical prefix

The finite list at level N is extended to length M by running the
least first-discovery model. For N≤M this map is injective and its
image is exactly the M-words admitting a Soon N realization.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge.Language
open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active Bilateral.Active.Focus
open Pigment BlackCountBound
open BlackCountBound.Lexicon (count)

variable {s t : State} {M N T n a b : Nat} {w u : List Bool}

def prolong (M : Nat) (w : List Bool) := Ledger.tape (base w) M

def early (N M : Nat) := (Prism.tree N).map (prolong M)

theorem shorten (h : N≤M) (he : Ledger.tape s M=Ledger.tape t M) :
    Ledger.tape s N=Ledger.tape t N :=
  Ledger.tape_eq.mpr fun i hi => Ledger.tape_eq.mp he i (Nat.lt_of_lt_of_le hi h)

theorem extend (hs : Soon s N) (M : Nat) :
    prolong M (Ledger.tape s N)=Ledger.tape s M :=
  Ledger.tape_eq.mpr fun i _ => (predicted hs i).symm

theorem injective (h : N≤M) (hw : w∈Prism.tree N) (hu : u∈Prism.tree N)
    (he : prolong M w=prolong M u) : w=u := by
  have hh := shorten h (s:=base w) (t:=base u) he
  rwa [(build hw).1,(build hu).1] at hh

theorem early_nodup (h : N≤M) : (early N M).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (Prism.unique N)
  intro x y hx hy hne he
  exact hne (injective h hx hy he)

theorem early_size (N M : Nat) : (early N M).length=count N := List.length_map _

theorem early_iff : w∈early N M ↔ ∃ s, Soon s N ∧ Ledger.tape s M=w := by
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    exact ⟨base u,soon hu,rfl⟩
  rintro ⟨s,hs,rfl⟩
  exact List.mem_map.mpr ⟨_,listed s N,extend hs M⟩

theorem early_subset (N M : Nat) : early N M ⊆ Prism.tree M := by
  intro w hw
  obtain ⟨s,_,rfl⟩ := early_iff.mp hw
  exact listed s M

theorem early_test (h : N≤M) (hs : Soon s M) :
    Ledger.tape s M∈early N M ↔ Soon s N := by
  constructor
  · intro he
    obtain ⟨t,ht,hm⟩ := early_iff.mp he
    exact (shared (monotone ht h) hs hm).mp ht
  exact fun ht => early_iff.mpr ⟨s,ht,rfl⟩

end LangtonsAnt.SignTrace.Grid.Local.Bridge.Language
