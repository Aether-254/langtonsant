import PocketFit

/-!
# The last queried site at radii three through six

In each case the new site is a translate of phase seven. No previous
visit is possible by the leading-phase lemma. The actual first read
is white; the point is genuinely absent from the minimum realization,
even when it lies in the small bounding box of that realization.
-/
namespace LangtonsAnt.Pigment.Pocket
open Dial Fuse Seal Meter SpanRay
set_option maxHeartbeats 0
variable {R k : Nat} {i : Fin 104} {p : Point}

def origin : Nat → Fin 104
  | 3 => 85
  | 4 => 2
  | 5 => 13
  | _ => 31

def blocks (R : Nat) : Nat :=
  if R≤4 then 2 else if R=5 then 3 else 4

def TargetOK : Prop := hue (7 : Fin 104).val=false ∧ ∀ R∈radii,
  capacity (origin R)≤R ∧
  Near (point (origin R)) R (shift (blocks R) (point 7)) ∧
  104*blocks R+7+1=(origin R).val+budget R

structure Target (i : Fin 104) (R : Nat) (p : Point) : Prop where
  fit : Fits i R
  inside : Near (point i) R p
  clean : p∉mask i
  atEnd : (run (face i) (budget R-1)).pos=p
  absent : ∀ t<budget R-1, (run (face i) t).pos≠p

theorem first_clear {t : Nat} (early : ∀ q<t, (run (face i) q).pos≠p)
    (hit : (run (face i) t).pos=p) (white : hue (i.val+t)=false) : p∉mask i := by
  intro m
  have black := (mem_mask.mp m).2
  rw [←TraceHull.untouched (face i) t p early,←hit,face,←run_add] at black
  change readColor root (i.val+t)=true at black
  rw [root_track.reads,white] at black
  contradiction

theorem leading_target {j : Fin 104} (a : Leading j) (b : hue j.val=false)
    (r : R∈radii) (fit : Fits i R) (inside : Near (point i) R (shift k (point j)))
    (time : 104*k+j.val+1=i.val+budget R) : Target i R (shift k (point j)) := by
  have u := positive r
  have hit : (run (face i) (budget R-1)).pos=shift k (point j) := by
    rw [face,←run_add,show i.val+(budget R-1)=104*k+j.val by omega,at_time]
  have early : ∀ t<budget R-1, (run (face i) t).pos≠shift k (point j) := by
    intro t l e
    have z := a.before e
    omega
  refine ⟨fit,inside,first_clear early hit ?_,hit,early⟩
  unfold hue certifiedColor at b ⊢
  rw [show (i.val+(budget R-1)+2)%104=(j.val+2)%104 by omega]
  exact b

theorem target (h : CapacityOK) (d : TargetOK) (r : R∈radii) :
    Target (origin R) R (shift (blocks R) (point 7)) := by
  obtain ⟨l,u,e⟩ := d.2 R r
  exact leading_target markers.2.2.1 d.1 r ((fits_iff h).mpr l) u e

#print axioms first_clear
#print axioms leading_target
#print axioms target
end LangtonsAnt.Pigment.Pocket
