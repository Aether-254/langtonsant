import SealReach
import SealRepeat

/-!
# Exact edges of late phase-two blocks

Old ink is confined to the original finite disturbance;
subsequent ink is confined by the live strip and stencil.
-/
namespace LangtonsAnt.Pigment.Seal
open Palette Fourteen
set_option maxHeartbeats 0
variable {s : State}

structure Outline (b : Board) (X Y : Int) : Prop where
  far : 1<X ∧ Y<0
  east : b (X+5,Y+2)=true
  south : b (X,Y-1)=true
  bounds : ∀ p, b p=true → p.1≤X+5 ∧ Y-1≤p.2 ∧
    (norm p:Int)<2*(X-1) ∧ (norm p:Int)< -2*Y

private theorem coords {p : Point} {C : Nat} (h : norm p≤C) :
    -(C:Int)≤p.1 ∧ p.1≤C ∧ -(C:Int)≤p.2 ∧ p.2≤C := by
  unfold norm at h
  omega

private theorem both {p : Point} {X Y : Int} {k : Nat}
    (far : 3*(k:Int)<2*(X-1) ∧ 3*(k:Int)< -2*Y)
    (l : -3*(k:Int)≤p.1) (r : p.1≤3*(k:Int))
    (b : -3*(k:Int)≤p.2) (a : p.2≤3*(k:Int)) :
    (norm p:Int)<2*(X-1) ∧ (norm p:Int)< -2*Y := by
  have le : norm p≤3*k := by unfold norm;omega
  omega

theorem Track.outline (h : Track s) (hf : FiniteSupport s.board) :
    ∃ K, ∀ k≥K, Outline (run s (104*k)).board
      (run s (104*k)).pos.1 (run s (104*k)).pos.2 := by
  obtain ⟨f,rfl⟩ := finite_form hf
  let C := radius f
  have small : norm f.pos≤C := norm_le (s:=f) (p:=f.pos) (by simp [points])
  refine ⟨4*C+20,?_⟩
  intro k lk
  let X := f.pos.1+2*(k:Int)
  let Y := f.pos.2-2*(k:Int)
  obtain ⟨track,pos⟩ := h.blocks k
  have mask : SeedMatch X (X+Y-2) (run f.toState (104*k)).board := by
    have hm := track.matches
    rw [pos] at hm
    exact hm
  have a := markers mask
  rw [pos]
  change Outline _ X Y
  have org := coords small
  have far : 3*(k:Int)<2*(X-1) ∧ 3*(k:Int)< -2*Y := by unfold X Y;omega
  refine ⟨by omega,a.1,a.2,?_⟩
  intro p hp
  by_cases v : ∃ i<104*k, (run f.toState i).pos=p
  · obtain ⟨i,_,e⟩ := v
    have active := seed_stays h.heading h.matches i
    rw [e] at active
    obtain ⟨xmin,l,u,_⟩ := active
    change f.pos.1≤p.1 at xmin
    change weight f.pos-2≤weight p at l
    change weight p≤weight f.pos-2+10 at u
    have b := reach mask (p:=p) (by unfold X Y weight;unfold weight at l;omega)
      (by unfold X Y weight;unfold weight at u;omega) hp
    unfold weight at u
    exact ⟨b.1,b.2,both far (by omega) (by unfold X at b;omega)
      (by unfold Y at b;omega) (by omega)⟩
  have eq := TraceHull.untouched f.toState (104*k) p (fun i hi hit => v ⟨i,hi,hit⟩)
  rw [eq] at hp
  have m : p∈f.black := by simpa [FiniteState.toState] using hp
  have size : norm p≤C := norm_le (s:=f) (List.mem_cons_of_mem _ m)
  have c := coords size
  exact ⟨by omega,by omega,both far (by omega) (by omega) (by omega) (by omega)⟩

#print axioms Track.outline
end LangtonsAnt.Pigment.Seal
