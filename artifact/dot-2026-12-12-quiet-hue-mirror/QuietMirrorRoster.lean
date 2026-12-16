import QuietMirrorWord

/-!
# Exact halving of the discovery-mask roster

For positive length the two tints of the first read contribute
the same number of entries, including the variable mask costs.
No assertion is made that the retained entries are irredundant.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueMirror
open Pigment
open Pigment.Prism (span tree)
open HueMarks (Word Key row)

def tint (n : Nat) (b : Bool) := (tree n).filter (fun w => shade w==b)
def roster (n k : Nat) := (tint n false).flatMap (row k)
def size (n k : Nat) := (roster n k).length

variable {w : Word} {n : Nat} {b : Bool}

theorem selected : w∈tint n b ↔ w∈tree n ∧ shade w=b := by
  simp only [tint,List.mem_filter,beq_iff_eq]

theorem switch (hn : 0<n) (h : w∈tint n b) : invert w∈tint n (!b) := by
  obtain ⟨hw,rfl⟩ := selected.mp h
  refine selected.mpr ⟨reflected_word hw,?_⟩
  have hh := Prism.width hw
  cases w with
  | nil => simp at hh;omega
  | cons _ _ => rfl

theorem paired (hn : 0<n) :
    ((tint n false).map invert).Perm (tint n true) := by
  have hd : (tint n false).Nodup := (Prism.unique n).filter _
  have hx : ((tint n false).map invert).Nodup :=
    List.Pairwise.map _ (fun _ _ hn he =>
      hn (by simpa only [inversion] using congrArg invert he)) hd
  apply (List.perm_ext_iff_of_nodup hx ((Prism.unique n).filter _)).mpr
  intro w
  constructor
  · intro hw
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
    exact switch hn hu
  intro hw
  exact List.mem_map.mpr ⟨invert w,switch hn hw,inversion _⟩

theorem parted (n : Nat) : (tint n true++tint n false).Perm (tree n) := by
  simpa [tint] using List.filter_append_perm shade (tree n)

theorem balanced (hn : 0<n) (k : Nat) :
    ((tint n true).flatMap (row k)).length=size n k := by
  rw [←((paired hn).flatMap_right (row k)).length_eq,size,roster,
    List.length_flatMap,List.length_flatMap,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  simp only [Function.comp_apply,HueMarks.row_length,reflected_span (selected.mp hw).1]

theorem halved (hn : 0<n) (k : Nat) : 2*size n k=HueMarks.size n k := by
  rw [HueMarks.size,HueMarks.roster,←((parted n).flatMap_right (row k)).length_eq,
    List.flatMap_append,List.length_append,balanced hn,Nat.two_mul]
  rfl

theorem positive_price (hn : 0<n) (k : Nat) :
    10^n*size n k≤7*17^n*Gloss.volume n k := by
  have hp := HueMarks.geometric n k
  rw [←halved hn k,Nat.mul_left_comm] at hp
  rw [Nat.mul_assoc 14] at hp
  rw [Nat.mul_assoc 7]
  omega

end LangtonsAnt.BlackCountBound.Sluice.HueMirror
