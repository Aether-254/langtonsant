import SluiceEviction
import PowerVisits

/-!
# Half of the open rows begin with a black read

An open row is a W-read word whose next position has not yet
been queried. Such a row has two children; other rows have one.
Reflection with color complementation pairs open rows by their
initial bit. This is a symmetry of the unrestricted language,
not an assertion that it preserves finite support.
-/

namespace LangtonsAnt.BlackCountBound.Sluice
open Pigment.Ledger (tape First)
open Pigment.Prism (tree openBit children)
open Lexicon (count)

def fertile (W : Nat) := (tree W).filter openBit
def shade (x : List Bool) := x.headD false
def half (W : Nat) (b : Bool) := (fertile W).filter (fun x => shade x==b)
def invert (x : List Bool) := x.map Bool.not

variable {W : Nat} {b : Bool} {x : List Bool} {s : State}

theorem branching (D : List (List Bool)) :
    (D.flatMap children).length = D.length + (D.filter openBit).length := by
  induction D with
  | nil => rfl
  | cons x D ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,List.filter_cons,children]
    cases h : openBit x <;> simp <;> omega

theorem level_size (W : Nat) :
    count (W+1) = count W+(fertile W).length := by
  rw [count,←(Pigment.Prism.level W).length_eq,branching]
  rfl

theorem fertile_iff : x∈fertile W ↔ x∈tree W ∧ openBit x=true :=
  List.mem_filter

theorem half_iff : x∈half W b ↔ x∈fertile W ∧ shade x=b := by
  simp only [half,List.mem_filter,beq_iff_eq]

theorem inversion (x : List Bool) : invert (invert x)=x := by
  simp [invert,Function.comp_def]

theorem read (s : State) (n : Nat) :
    readColor (RangePower.mirror s) n = !(readColor s n) := by
  unfold readColor RangePower.mirror
  rw [StripRow.view_run]
  simp [StripRow.view,StripRow.point,
    StripRow.signed,StripRow.tint]

theorem mirrored (s : State) (n : Nat) :
    tape (RangePower.mirror s) n=invert (tape s n) := by
  rw [tape,invert,tape,List.map_map]
  exact List.map_inj_left.mpr (fun i _ => read s i)

theorem reflected (h : First s W) : First (RangePower.mirror s) W := by
  intro i hi he
  apply h i hi
  unfold RangePower.mirror at he
  rw [StripRow.view_run,StripRow.view_run] at he
  simpa [StripRow.view,StripRow.point,
    StripRow.signed,Prod.ext_iff] using he

theorem symmetric (h : x∈fertile W) : invert x∈fertile W := by
  obtain ⟨ht,ho⟩ := fertile_iff.mp h
  obtain ⟨s,rfl⟩ := Pigment.Prism.tree_iff.mp ht
  rw [←mirrored]
  exact fertile_iff.mpr ⟨Pigment.Prism.tree_iff.mpr ⟨_,rfl⟩,
    (Pigment.Prism.bit _ _).mpr (reflected ((Pigment.Prism.bit _ _).mp ho))⟩

theorem opposite (hW : 0<W) (hx : x∈half W b) : invert x∈half W (!b) := by
  obtain ⟨hf,rfl⟩ := half_iff.mp hx
  refine half_iff.mpr ⟨symmetric hf,?_⟩
  have hh := Pigment.Prism.width (fertile_iff.mp hf).1
  cases x with
  | nil => simp at hh;omega
  | cons _ _ => rfl

theorem side_bound (hW : 0<W) (b : Bool) :
    (half W b).length≤(half W (!b)).length := by
  have hn : (half W b).Nodup := ((Pigment.Prism.unique W).filter _).filter _
  have hu : ((half W b).map invert).Nodup :=
    List.Pairwise.map _ (fun _ _ hn he =>
      hn (by simpa only [inversion] using congrArg invert he)) hn
  have hs : (half W b).map invert ⊆ half W (!b) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact opposite hW hy
  have := hu.length_le_of_subset hs
  rwa [List.length_map] at this

theorem doubled (hW : 0<W) : 2*(half W true).length=(fertile W).length := by
  have he : (half W true).length=(half W false).length :=
    Nat.le_antisymm (side_bound hW true) (side_bound hW false)
  have ht := (List.filter_append_perm shade (fertile W)).length_eq
  rw [List.length_append] at ht
  have hs : (half W true).length+(half W false).length=(fertile W).length := by
    simpa [half] using ht
  omega

theorem growth (hW : 0<W) :
    count (W+1)=count W+2*(half W true).length := by
  rw [doubled hW,level_size]

end LangtonsAnt.BlackCountBound.Sluice
