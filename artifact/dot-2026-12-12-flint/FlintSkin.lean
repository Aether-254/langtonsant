import FlintSeam

/-!
# The exposed side of a thin row

Orient the local compass toward the closed four-label seam. Its
opposite side is the exposed one. The period and the actual lane
coordinate have not been reversed.
-/
namespace LangtonsAnt.OddTransit.Light
open TwoCellDiagonal Wall
variable {P : Nat} {r : Nat → Bool} {t : Int} {b : Bool} {i j : Nat}

def neighbor (t : Int) (b : Bool) := if b then t+2 else t-2
def outer (t : Int) (b : Bool) := if b then t-1 else t+1
def shift (P : Nat) (r : Nat → Bool) (b : Bool) (x : Int) :=
  (x + if b then 1 else -1) % (wordDrift P r).1

theorem shift_inv (i : Nat) : right P r (shift P r false (lane P r i)) = lane P r i := by
  unfold right shift
  simp only [Bool.false_eq_true,↓reduceIte,Int.emod_add_emod]
  rw [show lane P r i+ -1+1=lane P r i by omega]
  exact Int.emod_emod _ _

theorem shift_ne (hk : 2 ≤ (wordDrift P r).1) (b : Bool) (i : Nat) :
    shift P r b (lane P r i) ≠ lane P r i := by
  cases b
  · intro h
    have := shift_inv (P:=P) (r:=r) i
    rw [h] at this
    exact turn_right_ne hk i this
  · exact turn_right_ne hk i

theorem shift_inject (he : shift P r b (lane P r i) = shift P r b (lane P r j)) :
    lane P r i = lane P r j := by
  cases b
  · have := congrArg (right P r) he
    rwa [shift_inv,shift_inv] at this
  · exact right_inject he

theorem shifted (hi : i < P) (ho : outDir r i = east b) :
    shift P r b (lane P r i) = lane P r (nextPhase P i) := by
  cases b
  · have he := lane_west hi ho
    have hh := congrArg (shift P r false) he.symm
    rw [hh]
    unfold right shift
    simp only [Bool.false_eq_true,↓reduceIte,Int.emod_add_emod]
    rw [show lane P r (nextPhase P i)+1+ -1=lane P r (nextPhase P i) by omega]
    exact Int.emod_emod _ _
  · exact lane_east hi ho

theorem down_lane (hi : i < P) (ho : outDir r i = south b) :
    lane P r (nextPhase P i) = lane P r i := by
  cases b
  · exact lane_vertical hi (.inl ho)
  · exact lane_vertical hi (.inr ho)

structure Skin (P : Nat) (r : Nat → Bool) (t : Int) (b : Bool) where
  up : Nat
  down : Nat
  wu : Nat
  wd : Nat
  up_mem : up ∈ layerPhases P r t
  down_mem : down ∈ layerPhases P r t
  wu_mem : wu ∈ layerPhases P r t
  wd_mem : wd ∈ layerPhases P r t
  up_black : r up = true
  down_black : r down = true
  wu_white : r wu = false
  wd_white : r wd = false
  wu_pre : predecessor P r up wu
  wd_pre : predecessor P r down wd
  sep : wu ≠ wd
  cover : ∀ i ∈ layerPhases P r t, i = up ∨ i = down ∨ i = wu ∨ i = wd
  up_in : inDir r up = east b
  down_in : inDir r down = west b
  up_out : outDir r up = north b
  down_out : outDir r down = south b
  wu_in : inDir r wu = east b
  wd_in : inDir r wd = east b
  wu_out : outDir r wu = south b
  wd_out : outDir r wd = south b
  offset : lane P r up ≠ shift P r b (lane P r down)

structure OpenEnd (P : Nat) (r : Nat → Bool) (t : Int) (b : Bool) where
  word : ConsistentWord P r
  zero : layer (wordDrift P r) = 0
  odd : t%2=1
  lo : Skin P r t b

namespace Seam
variable (A : Seam P r t) (hk : 2 ≤ (wordDrift P r).1)
include A hk

theorem white_dir {x : Node} (hw : x∈whites) :
    inDir r (A.phase x) = east (!high x) ∧ outDir r (A.phase x) = south (!high x) := by
  have hn := A.no_return checked hk hw
  have hh := A.horiz x
  have hc := (A.white_iff x).mpr hw
  cases hl : high x <;> cases hd : inDir r (A.phase x) <;>
    simp [source,hl,beta,hd,hc,Direction.horizontal,outDir,turn,Direction.right,east,south] at hh hn ⊢

end Seam

theorem bare_above (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1) (ht : t%2=1)
    (L : Row P r t) (U : Face P r (t+2) false) : Nonempty (OpenEnd P r t true) := by
  let A : Seam P r t := ⟨h,hz,ht,L.face true,U⟩
  obtain ⟨ia,oa⟩ := A.white_dir hk (x:=.a) (by decide)
  obtain ⟨ib,ob⟩ := A.white_dir hk (x:=.b) (by decide)
  refine ⟨h,hz,ht,L.up,L.down,L.wu,L.wd,L.up_mem,L.down_mem,L.wu_mem,L.wd_mem,L.up_black,
    L.down_black,L.wu_white,L.wd_white,L.wu_pre,L.wd_pre,L.sep,L.cover,?_,?_,?_,?_,
    ia,ib,oa,ob,A.offset hk⟩
  · have ha : alpha r (A.phase .U) = false := L.up_alpha
    have hh := A.horiz .U
    change inDir r (A.phase .U) = .east
    cases hd : inDir r (A.phase .U) <;> simp [alpha,hd,Direction.horizontal] at ha hh ⊢
  · exact A.target_dir (x:=.C) L.down_alpha
  · exact A.source_dir (x:=.U) L.up_beta
  · have ha : beta r (A.phase .C) = false := L.down_beta
    change outDir r (A.phase .C) = .south
    rcases A.out_axis .C with e|e <;> simp [beta,e] at ha ⊢

theorem bare_below (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1) (ht : t%2=1)
    (L : Face P r t true) (U : Row P r (t+2)) : Nonempty (OpenEnd P r (t+2) false) := by
  let A : Seam P r t := ⟨h,hz,ht,L,U.face false⟩
  obtain ⟨ia,oa⟩ := A.white_dir hk (x:=.c) (by decide)
  obtain ⟨ib,ob⟩ := A.white_dir hk (x:=.d) (by decide)
  refine ⟨h,hz,by omega,U.down,U.up,U.wd,U.wu,U.down_mem,U.up_mem,U.wd_mem,U.wu_mem,
    U.down_black,U.up_black,U.wd_white,U.wu_white,U.wd_pre,U.wu_pre,Ne.symm U.sep,
    ?_,?_,?_,?_,?_,ia,ib,oa,ob,?_⟩
  · intro i hi
    have := U.cover _ hi
    grind
  · have ha : alpha r (A.phase .D) = true := U.down_alpha
    have hh := A.horiz .D
    change inDir r (A.phase .D) = .west
    cases hd : inDir r (A.phase .D) <;> simp [alpha,hd,Direction.horizontal] at ha hh ⊢
  · exact A.target_dir (x:=.V) U.up_alpha
  · exact A.source_dir (x:=.D) U.down_beta
  · have ha : beta r (A.phase .V) = true := U.up_beta
    change outDir r (A.phase .V) = .north
    rcases A.out_axis .V with e|e <;> simp [beta,e] at ha ⊢
  · intro he
    have h₀ : lane P r U.up ≠ right P r (lane P r U.down) := A.offset_high hk
    rw [he,shift_inv] at h₀
    exact h₀ rfl

end LangtonsAnt.OddTransit.Light
