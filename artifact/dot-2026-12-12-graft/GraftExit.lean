import PaletteRadius
import DelayedHighway

/-!
# First departure from an origin-centred square

In the rotated coordinates of the outgoing step, the *entire*
previous path is in x ≤ K, and the new head is at (K+1,Y)
facing east. The radius here is independent of the ultimate drift.
-/
namespace LangtonsAnt.Pigment.Graft
open Palette
set_option maxHeartbeats 700000
variable {s : State} {K N t : Nat} {r : Direction} {Y : Int}

structure Exit (s : State) (K t : Nat) (r : Direction) (Y : Int) : Prop where
  past : ∀ i<t, norm (run s i).pos≤K
  edge : rotatePoint r (run s t).pos=((K:Int)+1,Y)
  heading : rotateDir r (run s t).dir=.east
  side : Y.natAbs≤K

theorem dist (s : State) (i : Nat) :
    norm (run s i).pos≤norm s.pos+i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [run_succ]
    let d := (step (run s i)).dir
    change norm (move (run s i).pos d)≤_
    cases d <;> simp only [move,norm] at * <;> omega

theorem farther (s : State) (K : Nat) : ∃ i, K<norm (run s i).pos := by
  let axis := (List.range (2*K+1)).map fun i : Nat => (i:Int)-K
  let square := axis.flatMap fun a => axis.map fun b => (a,b)
  obtain ⟨n,h⟩ := escapes_finite_set s square
  refine ⟨n,Nat.lt_of_not_ge ?_⟩
  intro small
  apply h
  unfold norm at small
  have mem (a : Int) (e : a.natAbs≤K) : a∈axis :=
    List.mem_map.mpr ⟨(a+K).toNat,List.mem_range.mpr (by omega),by omega⟩
  exact List.mem_flatMap.mpr ⟨_,mem (run s n).pos.1 (by omega),
    List.mem_map.mpr ⟨_,mem (run s n).pos.2 (by omega),rfl⟩⟩

theorem crossing (p : Point) (d : Direction)
    (old : norm p≤K) (far : K<norm (move p d)) :
    ∃ r Y, rotatePoint r (move p d)=((K:Int)+1,Y) ∧
      rotateDir r d=.east ∧ Y.natAbs≤K := by
  let r := (inverseRotation d).right
  have e : rotateDir r d=.east := by unfold r;cases d <;> rfl
  have a := norm_rotate r p
  have b := norm_rotate r (move p d)
  rw [rotatePoint_move,e] at b
  refine ⟨r,(rotatePoint r p).2,?_,e,?_⟩
  · rw [rotatePoint_move,e]
    apply Prod.ext <;> simp only [move,norm] at * <;> omega
  unfold norm at a old
  omega

theorem depart (s : State) (room : norm s.pos+N≤K) :
    ∃ t>N, ∃ r Y, Exit s K t r Y := by
  obtain ⟨t,h,b⟩ := exists_first_nat _ (farther s K)
  have a := dist s t
  have f : N<t := by omega
  have past (i) (u : i<t) : norm (run s i).pos≤K := Nat.le_of_not_lt (b i u)
  cases t with
  | zero => omega
  | succ n =>
    obtain ⟨r,Y,p,d,l⟩ := crossing (run s n).pos (run s (n+1)).dir
      (past n (by omega)) h
    exact ⟨_,f,r,Y,past,p,d,l⟩

theorem Exit.clear (a : Exit s K t r Y) {p : Point}
    (x : (K:Int)<(rotatePoint r p).1) : ∀ i<t, (run s i).pos≠p := by
  intro i l e
  have b := a.past i l
  rw [e,←norm_rotate r] at b
  unfold norm at b
  omega

#print axioms dist
#print axioms farther
#print axioms crossing
#print axioms depart
#print axioms Exit.clear
end LangtonsAnt.Pigment.Graft
