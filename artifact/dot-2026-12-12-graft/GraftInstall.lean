import GraftStencil
import LedgerSpare

/-!
# Install a fixed initial patch without disturbing the old prefix
-/
namespace LangtonsAnt.Pigment.Graft
open Palette Fourteen Seal Ledger
set_option maxHeartbeats 750000
variable {K t : Nat} {r : Direction} {Y : Int} {f g : FiniteState}

def plant (f : FiniteState) (K : Nat) (r : Direction) (Y : Int) : FiniteState :=
  {f with black := f.black ++ extra K r Y}

theorem in_box (h : radius f≤K) {p : Point} (m : p∈f.black) : norm p≤K :=
  Nat.le_trans (norm_le (s:=f) (List.mem_cons_of_mem _ m)) h

theorem exact_price (f : FiniteState) (K : Nat) (r : Direction) (Y : Int) :
    (plant f K r Y).black.length=f.black.length+14 := by
  rw [plant,List.length_append,size]

theorem new_cells (h : radius f≤K) (r : Direction) (Y : Int) :
    ∀ p∈f.black, p∉extra K r Y := by
  intro p a b
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp b
  exact Nat.not_lt_of_ge (in_box h a) (outside ..)

theorem clean (d : f.black.Nodup) (h : radius f≤K) (r : Direction) (Y : Int) :
    (plant f K r Y).black.Nodup := by
  refine List.nodup_append.mpr ⟨d,distinct ..,?_⟩
  exact fun _ a _ b e => new_cells h r Y _ a (e.symm ▸ b)

theorem interior (f : FiniteState) (r : Direction) (Y : Int) (p : Point)
    (q : norm p≤K) : (plant f K r Y).toState.board p=f.toState.board p := by
  apply decide_eq_decide.mpr
  rw [plant,List.mem_append]
  apply or_iff_left_of_imp
  intro a
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp a
  exact (Nat.not_lt_of_ge q (outside ..)).elim

theorem Exit.kept (a : Exit f.toState K t r Y) :
    Match f (plant f K r Y) t :=
  ⟨rfl,rfl,(Fuse.cylinder (s:=(plant f K r Y).toState) (t:=f.toState) rfl rfl).mpr (fun i h => interior f r Y _ (a.past i h))⟩

theorem Exit.copied (a : Exit f.toState K t r Y) (m : Match f g t) :
    Exit g.toState K t r Y := by
  refine ⟨?_,?_,?_,a.side⟩
  · intro i h
    rw [(m.pose (Nat.le_of_lt h)).1]
    exact a.past i h
  · rw [(m.pose (Nat.le_refl _)).1]
    exact a.edge
  rw [(m.pose (Nat.le_refl _)).2]
  exact a.heading

theorem preset (h : radius f≤K) (r : Direction) (Y : Int) (i j : Nat)
    (hj : j≤10) (a : seedStart j≤i) :
    (plant f K r Y).toState.board (mark K r Y (i,j))=(seedColumn i).testBit j := by
  apply Bool.eq_iff_iff.mpr
  rw [←dots_iff hj a]
  change decide (mark K r Y (i,j)∈f.black++extra K r Y)=true ↔ _
  rw [decide_eq_true_eq,List.mem_append,member]
  have b : mark K r Y (i,j)∉f.black :=
    fun u => Nat.not_lt_of_ge (in_box h u) (outside ..)
  simp [b]

theorem launch (h : radius f≤K) (a : Exit f.toState K t r Y) :
    SeedMatch ((K:Int)+1) ((K:Int)+1+Y-2)
      (rotateState r (run (plant f K r Y).toState t)).board := by
  intro i j hj z
  let g := plant f K r Y
  change (run g.toState t).board (mark K r Y (i,j))=_
  rw [board_unchanged_of_avoids _ _ _ ((a.copied a.kept).clear (right_of ..))]
  exact preset h r Y i j hj z

#print axioms exact_price
#print axioms new_cells
#print axioms clean
#print axioms interior
#print axioms Exit.kept
#print axioms Exit.copied
#print axioms preset
#print axioms launch
end LangtonsAnt.Pigment.Graft
