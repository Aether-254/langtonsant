import SignLanguageExtend

/-!
# An exact first-use slice of the read language

This is a count of distinct M-words or, equivalently, distinct
infinite read streams across states in the slice. It does not assert
that one physical orbit attains this many times.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge.Language
open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active Bilateral.Active.Focus
open Pigment BlackCountBound
open BlackCountBound.Lexicon (count)

variable {s t : State} {M N T n a b : Nat} {w u : List Bool}

def Slice (s : State) (N M : Nat) := Soon s M ∧ ¬Soon s N

def stratum (N M : Nat) :=
  (Prism.tree M).filter fun w => !(early N M).contains w

theorem stratum_mem : w∈stratum N M ↔ w∈Prism.tree M ∧ w∉early N M := by
  simp [stratum]

theorem stratum_nodup (N M : Nat) : (stratum N M).Nodup := (Prism.unique M).filter _

theorem stratum_iff (h : N≤M) :
    w∈stratum N M ↔ ∃ s, Slice s N M ∧ Ledger.tape s M=w := by
  constructor
  · intro hw
    obtain ⟨hu,he⟩ := stratum_mem.mp hw
    have hb := (build hu).1
    refine ⟨base w,⟨soon hu,?_⟩,hb⟩
    intro hs
    exact he (early_iff.mpr ⟨_,hs,hb⟩)
  rintro ⟨s,⟨hs,ht⟩,rfl⟩
  exact stratum_mem.mpr ⟨listed s M,fun he => ht ((early_test h hs).mp he)⟩

theorem canonical (h : N≤M) (hw : w∈Prism.tree M) :
    w∈stratum N M ↔ Slice (base w) N M := by
  have hs := soon hw
  have hh := (early_test h hs)
  rw [(build hw).1] at hh
  rw [stratum_mem,Slice,hh,and_iff_right hw,and_iff_right hs]

theorem split (h : N≤M) :
    (early N M ++ stratum N M).Perm (Prism.tree M) := by
  have hn : (early N M ++ stratum N M).Nodup :=
    List.nodup_append.mpr ⟨early_nodup h,stratum_nodup _ _,by
      intro x hx y hy he
      exact (stratum_mem.mp hy).2 (he ▸ hx)⟩
  apply (List.perm_ext_iff_of_nodup hn (Prism.unique M)).mpr
  intro x
  rw [List.mem_append,stratum_mem]
  by_cases hx : x∈early N M
  · exact iff_of_true (Or.inl hx) (early_subset _ _ hx)
  simp [hx]

theorem balance (h : N≤M) :
    count N+(stratum N M).length=count M := by
  have he := (split h).length_eq
  rwa [List.length_append,early_size] at he

theorem size (h : N≤M) :
    (stratum N M).length=count M-count N := by have := balance h;omega

theorem zero (N : Nat) : stratum N N=[] := by
  exact List.length_eq_zero_iff.mp (by rw [size (Nat.le_refl _),Nat.sub_self])

end LangtonsAnt.SignTrace.Grid.Local.Bridge.Language
