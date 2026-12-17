import BasinCatchmentLift

/-!
# Actual bill plus both run ends is charged inside one fence

The fresh cut and starting condition are physical, not periodic
assumptions on the board. They are obtained by moving the whole
chosen slab far enough east.
-/
namespace LangtonsAnt.Basin.Catchment
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina
open Delta Estuary Strand Shoal

variable {s : State} {q : Bool} {r c d x y z X : Int} {P k m n i j : Nat} {l : List Int}

theorem halo (h : March s q P k) (hc : Clear s X) (t : ∀ i, r≤rank s q i)
    (u : Maximal k (columns s q P k r) c m) :
    ∃ x : Int, x%(k:Int)=c%(k:Int) ∧
      Credit (2*(m+(Strand.bill s q P k r 1 c m).length+1)) (Fence s q x (x+m) r) := by
  let b := (s.pos.1+P+2-c).toNat+(X+1-c).toNat
  have hb : s.pos.1+P+2-c ≤ (b:Int) ∧ X+1-c ≤ (b:Int) := by
    unfold b
    omega
  have hw : (b:Int)≤↑(b*k) := Int.ofNat_le.mpr (Nat.le_mul_of_pos_right b h.speed)
  let x := c+↑(b*k)
  have p : s.pos.1+P+2≤x ∧ X+1≤x := by unfold x;omega
  have e : x%(k:Int)=c%(k:Int) := by
    unfold x
    rw [Int.natCast_mul,Int.add_mul_emod_self_right]
  have v : Run s q x r m := by
    refine ⟨⟨by omega,fun _ z => hc _ (by omega),by omega,
      fun _ _ _ => missing t (by omega)⟩,?_⟩
    intro z l g
    exact Strand.copy h (u.slab.same e _ l g) (by omega)
  have w := Weir.halo v u.pos (inside h (Nat.le_of_lt u.short) (by omega) e)
  refine ⟨x,e,?_⟩
  generalize (Strand.bill s q P k r 1 c m).length=n at w ⊢
  rw [show 2*(m+n+1)=m+n+(m+n+2) by omega]
  exact w

end LangtonsAnt.Basin.Catchment
