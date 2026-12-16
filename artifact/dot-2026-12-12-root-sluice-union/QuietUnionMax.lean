import QuietUnionStack

/-!
# Exact comparison with single-center profiles

The envelope dominates every contributing profile. At a given
snapshot each hue attains its own maximum on some observation
unless the input list is empty. The four maximizers can differ.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankUnion
open RangePower.Root.Phase (Hue part total)
open RankClip (over profile pulse phase)
open RankArea (height)
noncomputable section

def piece (s : State) (e : View) (C : Hue) (i : Nat) :=
  over (fun j => pulse e.time (phase s C) (height s e.time (part C e.sites) j) i) (count e C)

variable {s : State} {E F : List View} {e : View} {C : Hue} {i j k : Nat}

theorem cap_one (hh : Sound s e) (C : Hue) : capacity [e] C=count e C := by
  apply Nat.le_antisymm _ (fits (single.mpr hh) (List.mem_cons_self ..) _)
  have hd : (part C (pool [e])).Nodup := (nodup [e]).filter _
  apply hd.length_le_of_subset
  intro p hp
  obtain ⟨hx,hc⟩ := List.mem_filter.mp hp
  have he : p∈e.sites := by simpa [member] using hx
  exact List.mem_filter.mpr ⟨he,hc⟩

theorem singleton (hh : Sound s e) (C : Hue) (i : Nat) :
    load s [e] C i=piece s e C i := by
  rw [load,cap_one hh]
  have he (j : Nat) (hj : 0<j) (hk : j≤count e C) :
      mask s [e] C j i=pulse e.time (phase s C) (height s e.time (part C e.sites) j) i := by
    simp [mask,bit,hj,hk]
  exact Nat.le_antisymm (RankClip.sum_le (fun r hr ht => Nat.le_of_eq (he r hr ht)))
    (RankClip.sum_le (fun r hr ht => Nat.le_of_eq (he r hr ht).symm))

theorem alone (hh : Sound s e) (i : Nat) :
    envelope s [e] i=profile s e.time e.sites i :=
  congrArg total (funext fun C => singleton hh C i)

theorem contains (hE : Valid s E) (hF : Valid s F) (he : E⊆F) (C : Hue) (i : Nat) :
    load s E C i≤load s F C i := by
  by_cases hp : 0<load s E C i
  · apply (stack hF hp).mp
    obtain ⟨e,hh,hb⟩ := mask_one.mp ((stack hE hp).mpr (Nat.le_refl _))
    exact mask_one.mpr ⟨e,he hh,hb⟩
  omega

theorem monotone (hE : Valid s E) (hF : Valid s F) (he : E⊆F) (i : Nat) :
    envelope s E i≤envelope s F i := by
  have hh (C : Hue) := contains hE hF he C i
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hh _) (hh _)) (hh _)) (hh _)

theorem covers (hh : Valid s E) (he : e∈E) (i : Nat) :
    profile s e.time e.sites i≤envelope s E i := by
  rw [←alone (hh _ he)]
  exact monotone (single.mpr (hh _ he)) hh (by simp [he]) _

theorem maximum (hh : Valid s E) (hn : E≠[]) (C : Hue) (i : Nat) :
    ∃ e∈E, load s E C i=piece s e C i := by
  have hx (e) (he : e∈E) : piece s e C i≤load s E C i := by
    rw [←singleton (hh _ he)]
    exact contains (single.mpr (hh _ he)) hh (by simp [he]) _ _
  by_cases ht : 0<load s E C i
  · obtain ⟨e,he,hb⟩ := mask_one.mp ((stack hh ht).mpr (Nat.le_refl _))
    have hs := single.mpr (hh _ he)
    have hl : load s E C i≤load s [e] C i :=
      (stack hs ht).mp (mask_one.mpr ⟨e,List.mem_cons_self ..,hb⟩)
    rw [singleton (hh _ he)] at hl
    exact ⟨e,he,Nat.le_antisymm hl (hx _ he)⟩
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ hn
  have := hx _ he
  exact ⟨e,he,by omega⟩

theorem repeated (hh : Valid s E) (i : Nat) : envelope s (E++E) i=envelope s E i := by
  apply Nat.le_antisymm
  · exact monotone (append.mpr ⟨hh,hh⟩) hh (by simp) _
  exact monotone hh (append.mpr ⟨hh,hh⟩) (by simp) _

end
end LangtonsAnt.BlackCountBound.Sluice.RankUnion
