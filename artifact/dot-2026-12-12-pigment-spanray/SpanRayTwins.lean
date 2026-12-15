import SpanWitness
import SpanRayScreen

/-!
# Two equal-size starts in the same radius

Both starts use the same minimum realization. Put one extra black
site off the live strip for the first start, or at the last possible
first contact for the second. Even supplying the initial count, head
and direction does not distinguish them before that query.
-/
namespace LangtonsAnt.Pigment.SpanRay
open Dial Fuse Meter
set_option maxHeartbeats 0
variable {R : Nat} {p q : Point} {i : Fin 104}

theorem extra_bound (big : 7≤R) (inside : Near (point i) R p) :
    Bounded (shape i (p::mask i)).toState R := by
  intro u e
  have m : u∈p::mask i := of_decide_eq_true e
  rcases List.mem_cons.mp m with rfl|g
  · exact inside
  exact mask_inside big g

theorem harmless (big : 7≤R) (i : Fin 104) :
    ∃ q, Near (point i) R q ∧ q∉mask i ∧ Signal (shape i (q::mask i)).toState i := by
  let q : Point := ((point i).1+R,(point i).2+R)
  have off : ¬Zone i.val q := by
    intro a
    have u := (zone_band a).2.2
    have l := (point_live i).2.1
    simp only [weight,q] at u l
    omega
  refine ⟨q,by unfold Near q;simp only;omega,fun m => off (mem_mask.mp m).1,?_⟩
  apply (match_list (i:=i) (ps:=q::mask i)).mpr
  refine ⟨fun _ m => List.mem_cons_of_mem _ m,?_⟩
  intro u m a
  rcases List.mem_cons.mp m with rfl|e
  · exact (off a).elim
  exact e

theorem Late.twins (big : 7≤R) (l : Late i R p) :
    ∃ f g, Twins (horizon R-1) ((mask i).length+1) f g ∧
      Bounded f.toState R ∧ Bounded g.toState R := by
  obtain ⟨q,inside,unused,good⟩ := harmless big i
  have off : p∉mask i := by
    intro m
    have k := (mask_box m).2.1
    have a := l.far
    omega
  have window : Window (shape i (p::mask i)).toState i (horizon R-1) :=
    avoid (fun k _ => bare_signal i k) l.absent
  have a : Zone i.val p := zone_iff.mpr ⟨_,l.atEnd⟩
  refine ⟨shape i (q::mask i),shape i (p::mask i),
    ⟨List.nodup_cons.mpr ⟨unused,rewind_nodup _⟩,
      List.nodup_cons.mpr ⟨off,rewind_nodup _⟩,rfl,rfl,rfl,rfl,?_,⟨i,good⟩,?_⟩,
    extra_bound big inside,extra_bound big l.inside⟩
  · exact fun k h => (good k).trans (window k h).symm
  rintro ⟨j,h⟩
  have z := generous big
  obtain ⟨k,_,ne⟩ := from_one_more a off
  exact ne (pinned h.periodic window (by omega) k)

theorem hard (big : 7≤R) (m : Markers) :
    ∃ c f g, 12≤c ∧ c≤23 ∧ Twins (horizon R-1) c f g ∧
      Bounded f.toState R ∧ Bounded g.toState R := by
  obtain ⟨i,p,l⟩ := last big m
  obtain ⟨f,g,t,a,b⟩ := l.twins big
  have u := cardinal i
  exact ⟨_,f,g,by omega,by omega,t,a,b⟩

#print axioms extra_bound
#print axioms harmless
#print axioms Late.twins
#print axioms hard
end LangtonsAnt.Pigment.SpanRay
