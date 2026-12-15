import SluiceBranch

/-!
# Distinct suffixes which necessarily trigger a black event

Start with an open W-read row x beginning in black. Its fresh
black child x++[true] is legal. Reverse and complement that
W+1-letter word, then drop its final (white) letter to make
a W-key. We can restore the dropped white bit, so the resulting
keys are distinct.

At an occurrence of such a key the actual next read must be
white or a black miss: an old queried position has just one
legal continuation. In the white case the entire reversed
edge is present, forcing a black eviction.
-/

namespace LangtonsAnt.BlackCountBound.Sluice
open Pigment.Ledger (tape First)
open Pigment.Prism (tree openBit children)

def crop (x : List Bool) := (reverseBits (x++[true])).dropLast
def holes (W : Nat) := (half W true).map crop

variable {s : State} {W j t : Nat} {x y : List Bool}

theorem recover (h : x∈half W true) :
    crop x ++ [false]=reverseBits (x++[true]) := by
  have he := (half_iff.mp h).2
  cases x with
  | nil => contradiction
  | cons b bs =>
    change b=true at he
    subst b
    unfold crop reverseBits
    rw [List.cons_append,List.reverse_cons,List.map_append,List.map_singleton,
      List.dropLast_concat]
    rfl

theorem separate (hx : x∈half W true) (hy : y∈half W true)
    (he : crop x=crop y) : x=y := by
  have hr : reverseBits (x++[true])=reverseBits (y++[true]) := by
    rw [←recover hx,←recover hy,he]
  have ht := congrArg reverseBits hr
  rw [twice,twice] at ht
  exact List.append_cancel_right ht

theorem edge (h : x∈half W true) :
    crop x ++ [false] ∈ tree (W+1) := by
  obtain ⟨ht,ho⟩ := fertile_iff.mp (half_iff.mp h).1
  rw [recover h]
  exact reverse_word (Pigment.Prism.legal ht (by simp [children,ho]))

theorem initial (h : x++[false]∈tree (W+1)) :
    x∈tree W ∧ x++[false]∈children x := by
  obtain ⟨s,he⟩ := Pigment.Prism.tree_iff.mp h
  have ht := Pigment.Prism.step s W
  rw [he] at ht
  rw [Pigment.Gloss.tape_succ] at he
  have hh := (List.append_inj' he rfl).1
  rw [hh] at ht
  exact ⟨Pigment.Prism.tree_iff.mpr ⟨s,hh⟩,ht⟩

theorem holes_subset (W : Nat) : holes W ⊆ tree W := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  exact (initial (edge hx)).1

theorem distinct (W : Nat) : (holes W).Nodup := by
  have hn : (half W true).Nodup := ((Pigment.Prism.unique W).filter _).filter _
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp_of_mem (fun hx hy he ht => he (separate hx hy ht)) hn

theorem fresh (h : First (run s j) W) :
    (run s (j+W)).pos∉recentCells s W (j+W) := by
  intro hp
  obtain ⟨i,hi,hu,he⟩ := (mem_recentCells _ _ _ _).mp hp
  have ht := h (i-j) (by omega)
  rw [←run_add,Nat.add_sub_of_le (by omega : j≤i),←run_add] at ht
  exact ht he

theorem no_miss (h : tape (run s j) W++[false]∈tree (W+1))
    (hm : cacheMissBit s W (j+W)=false) :
    readColor (run s j) W=false := by
  by_cases ho : openBit (tape (run s j) W)=true
  · have hn := fresh ((Pigment.Prism.bit _ _).mp ho)
    simp [cacheMissBit,hn] at hm
    rwa [readColor,←run_add]
  have hw := (initial h).2
  have ha := Pigment.Prism.step (run s j) W
  rw [Pigment.Gloss.tape_succ] at ha
  simp only [children,ite_eq_right ho,List.mem_singleton] at hw ha
  exact List.singleton_inj.mp (List.append_inj' (ha.trans hw.symm) rfl).2

theorem triggers (hW : 0<W) (ht : W≤t) (h : readSuffix s W t∈holes W) :
    cacheMissBit s W t=true ∨ cacheEviction s W t≠[] := by
  cases hm : cacheMissBit s W t with
  | true => exact Or.inl rfl
  | false =>
    right
    obtain ⟨x,hx,he⟩ := List.mem_map.mp h
    rw [←Lexicon.repr] at he
    have hl := edge hx
    rw [he] at hl
    have hb := no_miss hl (by rwa [Nat.sub_add_cancel ht])
    have hh : tape (run s (t-W)) (W+1)=reverseBits (x++[true]) := by
      rw [Pigment.Gloss.tape_succ,hb,←he,recover hx]
    have hu := eviction hW (exposed hh (fertile_iff.mp (half_iff.mp hx).1).2)
    rw [Nat.sub_add_cancel ht] at hu
    exact List.ne_nil_of_mem hu

end LangtonsAnt.BlackCountBound.Sluice
