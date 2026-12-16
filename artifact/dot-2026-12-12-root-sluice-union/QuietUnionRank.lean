import QuietUnionSite

/-!
# Union at each individual rank

A positive bit for any one center certifies rank j in its hue,
hence also rank j among all pooled sites of that hue. Combining
centers by logical OR needs no disjointness between site sets.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankUnion
open RangePower.Root.Phase (Hue part total)
open RankClip (over)
noncomputable section

def load (s : State) (E : List View) (C : Hue) (i : Nat) :=
  over (fun j => mask s E C j i) (capacity E C)

def envelope (s : State) (E : List View) (i : Nat) := total (fun C => load s E C i)

variable {s : State} {E : List View} {e : View} {C : Hue} {i j k : Nat}

theorem stamped (hh : Sound s e) (hb : bit s e C j i=1) :
    j≤HueArea.count s (part C e.sites) i := by
  obtain ⟨hp,hc,ha,hz⟩ := bit_one.mp hb
  obtain ⟨⟨t,ht⟩,_⟩ := RankClip.each hh.1 hh.2 C hp hc
  exact RankClip.active ht ha hz

theorem rank (h : Valid s E) (hm : mask s E C j i=1) :
    0<j ∧ j≤capacity E C ∧ j≤HueArea.count s (part C (pool E)) i := by
  obtain ⟨e,he,hb⟩ := mask_one.mp hm
  obtain ⟨hp,hc,_⟩ := bit_one.mp hb
  have hs := h e he
  exact ⟨hp,Nat.le_trans hc (fits h he C),Nat.le_trans (stamped hs hb)
    (XorArea.restrict s (hs.1.filter _) (inside he C) i)⟩

theorem at_most (h : Valid s E) (C : Hue) (i j : Nat) :
    mask s E C j i≤RankArea.active (HueArea.count s (part C (pool E))) j i := by
  by_cases hm : mask s E C j i=1
  · rw [hm,RankArea.active,ite_eq_left (rank h hm).2.2]
    omega
  have := binary s E C j i
  omega

theorem prefix_cap (h : Valid s E) (C : Hue) (i k : Nat) :
    over (fun j => mask s E C j i) k≤min k (HueArea.count s (part C (pool E)) i) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    exact Nat.le_trans (Nat.add_le_add ih (at_most h C i (k+1)))
      (Nat.le_of_eq (congrFun (RankArea.clip (HueArea.count s (part C (pool E))) k).symm i))

theorem grouped (h : Valid s E) (C : Hue) (i : Nat) :
    load s E C i≤HueArea.count s (part C (pool E)) i :=
  Nat.le_trans (prefix_cap h C i _) (Nat.min_le_right _ _)

theorem pointwise (h : Valid s E) (i : Nat) :
    envelope s E i≤HueArea.count s (pool E) i := by
  have hh (C : Hue) := grouped h C i
  rw [←HueArea.decompose]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hh _) (hh _)) (hh _)) (hh _)

theorem full (h : Valid s E) (i : Nat) :
    envelope s E i≤(XorArea.support s i).length := by
  apply Nat.le_trans (pointwise h i)
  have hd : (HueArea.changes s (pool E) i).Nodup := (nodup E).filter _
  exact hd.length_le_of_subset
    (fun {_} hm => XorArea.support_mem.mpr (HueArea.member.mp hm).2)

end
end LangtonsAnt.BlackCountBound.Sluice.RankUnion
