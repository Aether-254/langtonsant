import PocketWitness

/-!
# Two equal-size starts in the same radius

Both starts use the same minimum realization. Put one extra black
site off the live strip for the first start, or at the last possible
first contact for the second. Even supplying the initial count, head
and direction does not distinguish them before that query.
-/
namespace LangtonsAnt.Pigment.Pocket
open Dial Fuse Meter SpanRay
set_option maxHeartbeats 0
variable {R : Nat} {p q : Point} {i : Fin 104}

theorem extra_bound (fit : Fits i R) (inside : Near (point i) R p) :
    Bounded (shape i (p::mask i)).toState R := by
  intro u e
  have m : u∈p::mask i := of_decide_eq_true e
  rcases List.mem_cons.mp m with rfl|g
  · exact inside
  exact fit _ g

theorem spare (l : 3≤R) (i : Fin 104) :
    ∃ q, Near (point i) R q ∧ ¬Zone i.val q := by
  by_cases high : 3≤weight (point i)
  · refine ⟨((point i).1+R,(point i).2+R),by unfold Near;simp only;omega,?_⟩
    intro z
    have u := (zone_band z).2.2
    simp only [weight] at u high
    omega
  refine ⟨((point i).1-R,(point i).2-R),by unfold Near;simp only;omega,?_⟩
  intro z
  have u := (zone_band z).2.1
  simp only [weight] at u high
  omega

theorem harmless (l : 3≤R) (i : Fin 104) :
    ∃ q, Near (point i) R q ∧ q∉mask i ∧ Signal (shape i (q::mask i)).toState i := by
  obtain ⟨q,near,off⟩ := spare l i
  refine ⟨q,near,fun m => off (mem_mask.mp m).1,?_⟩
  apply (match_list (i:=i) (ps:=q::mask i)).mpr
  refine ⟨fun _ m => List.mem_cons_of_mem _ m,?_⟩
  intro u m a
  rcases List.mem_cons.mp m with rfl|e
  · exact (off a).elim
  exact e

theorem Target.twins (r : R∈radii) (l : Target i R p) :
    ∃ f g, Twins (budget R-1) ((mask i).length+1) f g ∧
      Bounded f.toState R ∧ Bounded g.toState R := by
  obtain ⟨q,inside,unused,good⟩ := harmless (small.mp r).1 i
  have off := l.clean
  have window : Window (shape i (p::mask i)).toState i (budget R-1) :=
    avoid (fun k _ => bare_signal i k) l.absent
  have a : Zone i.val p := zone_iff.mpr ⟨_,l.atEnd⟩
  refine ⟨shape i (q::mask i),shape i (p::mask i),
    ⟨List.nodup_cons.mpr ⟨unused,rewind_nodup _⟩,
      List.nodup_cons.mpr ⟨off,rewind_nodup _⟩,rfl,rfl,rfl,rfl,?_,⟨i,good⟩,?_⟩,
    extra_bound l.fit inside,extra_bound l.fit l.inside⟩
  · exact fun k h => (good k).trans (window k h).symm
  rintro ⟨j,h⟩
  have z := positive r
  obtain ⟨k,_,ne⟩ := from_one_more a off
  exact ne (pinned h.periodic window (by omega) k)

theorem hard (h : CapacityOK) (d : TargetOK) (r : 3≤R) :
    ∃ c f g, 12≤c ∧ c≤23 ∧ Twins (budget R-1) c f g ∧
      Bounded f.toState R ∧ Bounded g.toState R := by
  by_cases e : 7≤R
  · rw [large e]
    exact SpanRay.hard e markers
  have z := small.mpr (show 3≤R ∧ R≤6 by omega)
  obtain ⟨f,g,t,a,b⟩ := (target h d z).twins z
  have u := cardinal (origin R)
  exact ⟨_,f,g,by omega,by omega,t,a,b⟩

#print axioms extra_bound
#print axioms spare
#print axioms harmless
#print axioms Target.twins
#print axioms hard
end LangtonsAnt.Pigment.Pocket
