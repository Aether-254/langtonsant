import SealBorder
import SealOutline

/-!
# A seven-layer oriented detector

The rightmost black point supplies the x anchor and the lowest
supplies the y anchor. Only the three tested lines and the live
footprint are used for color tests. Neither the head nor its
orientation nor elapsed time is supplied to the algorithm.
-/
namespace LangtonsAnt.Pigment.Seal
open Palette Frame Fourteen
set_option maxHeartbeats 0
variable {s : State} {n : Nat} {ps : List Point} {b : Board} {X Y : Int}

def ax (ps : List Point) : Int := peak ps-5
def ay (ps : List Point) : Int := 1-Frame.depth ps

def long (ps : List Point) : Prop :=
  (extent ps / 2 : Int)<ax ps-1 ∧ ay ps< -(extent ps / 2 : Int)

instance (ps : List Point) : Decidable (long ps) := by
  unfold long
  infer_instance

def glow (ps : List Point) : Bool := decide (long ps) && badge (ax ps) (ay ps) ps

theorem Side.reports (h : Side 7 b ps) : Reports b (ax ps) (ay ps) ps := by
  have ok (p : Point) (v : ax ps-1≤p.1 ∨ p.2=ay ps) : b p=true ↔ p∈ps := by
    refine ⟨fun e => ?_, h.sub p⟩
    by_cases m : p∈ps
    · exact m
    have out := h.hidden _ e m
    unfold ax ay at v
    omega
  constructor
  · intro p l
    exact ok p (by unfold Lines at l;omega)
  intro i j _ _
  exact ok _ (Or.inl (by simp only [site,seedPoint];omega))

theorem Outline.offsets (a : Outline b X Y) (h : Side 7 b ps) :
    ax ps=X ∧ ay ps=Y := by
  have far := a.far
  have east : X+5≤peak ps := by
    by_cases e : (X+5,Y+2)∈ps
    · exact le_peak e
    have k := (h.hidden _ a.east e).1
    simp only at k
    omega
  have south : -(Y-1)≤Frame.depth ps := by
    by_cases e : (X,Y-1)∈ps
    · exact le_depth e
    have k := (h.hidden _ a.south e).2
    simp only at k
    omega
  have hi : peak ps≤X+5 := by
    obtain ⟨p,m,r⟩ := tip_attained (proxy ps)
    change p.1=peak ps at r
    rw [←r]
    rcases List.mem_cons.mp m with e|e
    · rw [e];simp only [proxy];omega
    exact (a.bounds p (h.sub _ e)).1
  have lo : Frame.depth ps≤ -(Y-1) := by
    obtain ⟨p,m,r⟩ := tip_attained (proxy (ps.map (rotatePoint .west)))
    change p.1=Frame.depth ps at r
    rw [←r]
    rcases List.mem_cons.mp m with e|e
    · rw [e];simp only [proxy];omega
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp e
    have z := (a.bounds q (h.sub _ hq)).2.1
    change -q.2≤ -(Y-1)
    omega
  unfold ax ay
  omega

theorem Outline.long (a : Outline b X Y) (h : Side 7 b ps) : Seal.long ps := by
  unfold Seal.long
  rw [(a.offsets h).1,(a.offsets h).2]
  have m : extent ps ∈ (points (proxy ps)).map norm := List.max_mem (by simp [points])
  obtain ⟨p,hp,r⟩ := List.mem_map.mp m
  rcases List.mem_cons.mp hp with e|e
  · rw [←r,e]
    have f := a.far
    simp [norm,proxy]
    omega
  have g := (a.bounds _ (h.sub p e)).2.2
  omega

theorem glow_pos (h : Side 7 (run s n).board ps) (small : Fits s (extent ps))
    (e : glow ps=true) :
    Fresh s (ax ps) (ay ps) ∧ badge (ax ps) (ay ps) ps=true ∧ Track (run s n) := by
  rw [glow,Bool.and_eq_true,decide_eq_true_eq] at e
  have old := Fresh.of_fits small e.1.1 e.1.2
  obtain ⟨p,d,m⟩ := (badge_iff old h.reports).mp e.2
  exact ⟨old,e.2,track_of_seed d (by rw [p];exact m)⟩

theorem glow_of_outline (h : Side 7 (run s n).board ps) (small : Fits s (extent ps))
    (a : Outline (run s n).board (run s n).pos.1 (run s n).pos.2)
    (t : Track (run s n)) : glow ps=true := by
  have l := a.long h
  have old := Fresh.of_fits small l.1 l.2
  rw [glow,Bool.and_eq_true,decide_eq_true_eq,badge_iff old h.reports]
  rw [(a.offsets h).1,(a.offsets h).2]
  exact ⟨l,rfl,t.heading,t.matches⟩

#print axioms Side.reports
#print axioms Outline.offsets
#print axioms Outline.long
#print axioms glow_pos
#print axioms glow_of_outline
end LangtonsAnt.Pigment.Seal
