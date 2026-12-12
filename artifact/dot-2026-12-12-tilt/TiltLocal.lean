import TiltBarrier

/-! Combining the all-white and all-black certificates with the local
parity trim. Calling this lemma on a finite prefix requires no assumption
about the level of an earlier visit outside the window. -/
namespace LangtonsAnt.Oblique.Tilt
open WhiteBarrier

variable {s : State} {o : Bool} {X B : Int}

theorem opposite_axis (s : State) :
    axisParity (oppositeView s) = 1 - axisParity s := by
  unfold axisParity
  cases hd : s.dir <;>
    simp only [oppositeView,hd,mirror,weight,reflect,Direction.horizontal,
      Bool.false_eq_true,↓reduceIte] <;> omega

theorem local_block (hw : Window s o X B) (ha : B % 2 = axisParity s)
    (h0 : advance o s.pos < X-2)
    (hf : ∀ p, X-2 ≤ advance o p → s.board p = false) :
    ∀ t, advance o (run s t).pos < X+8 := by
  have hg := trim hw ha h0 hf
  have hl : (view o s).pos.1 < X := by rw [view_x]; omega
  have hs := view_fresh hf
  suffices hh : ∀ t, (run (view o s) t).pos.1 < X+8 from by
    simpa only [view_run,view_x] using hh
  cases o with
  | false =>
    apply blocked (good := fun a => Eight.masks2.has a) (b := 0) hl _ Eight.safe2.1
      Eight.safe2.2 _ hg
    · intro p hp
      rw [hs p (by have := hp.1; omega)]
      simp
    · intro y hlo hhi hy
      change (y+1)%2 = axisParity s at hy
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
  | true =>
    apply blocked (good := fun a => Mirror.tree.has a) hl _ Mirror.initial Mirror.safe _ hg
    · intro p hp
      rw [hs p (by have := hp.1; omega),Nat.testBit_two_pow_sub_one]
      unfold InWindow at hp
      unfold idx
      exact (decide_eq_true (by omega)).symm
    · intro y hlo hhi hy
      change (y+1)%2 = axisParity (oppositeView s) at hy
      rw [opposite_axis] at hy
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega

end LangtonsAnt.Oblique.Tilt
