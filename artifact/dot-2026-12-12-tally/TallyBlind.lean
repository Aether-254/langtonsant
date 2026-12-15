import TallyExact

/-!
# Reaching the same deadline without the initial heading

In a decidable pair of bounds, no extra move is needed to compensate
for the missing heading. Recover the first turn at a return; with
none, apply the white-origin test when the count allows it.
-/
namespace LangtonsAnt.Pigment.Tally
open Dial Seal Meter Fuse SpanRay Compass
set_option maxHeartbeats 0
variable {R C n : Nat} {f : FiniteState} {i : Fin 104}

def loopTest (R C n : Nat) (xs : List Point) : Bool :=
  (List.range n).any fun k =>
    decide (First xs k) && screen R C (decode xs n (!corner xs k))

def plainTest (R C n : Nat) (xs : List Point) :=
  screen R C (decode xs n false)

def positions (R C n : Nat) (xs : List Point) :=
  if R≤3 ∨ C≤10 ∨ Parallax.seen n xs=true then loopTest R C n xs else plainTest R C n xs

theorem loop_spec (d : Evidence) (box : Bounded f.toState R)
    (u : f.black.length≤C) (l : toll R C≤n) :
    loopTest R C n (steps f.toState n)=true ↔ Immediate f.toState ∧ Back f.toState n := by
  simp only [loopTest,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨k,a,h,b⟩
    rw [first_color a h,complete] at b
    have e := h.2.1
    rw [observed (by omega),observed (by omega),run_zero] at e
    exact ⟨(recognizes d.chart d.dots box u l).mp b,k,h.1,a,e⟩
  rintro ⟨x,y⟩
  obtain ⟨k,a,b⟩ := first_exists y
  refine ⟨k,a,b,?_⟩
  rw [first_color a b,complete]
  exact (recognizes d.chart d.dots box u l).mpr x

theorem charged (l : 92<n) (box : Bounded f.toState R)
    (h : Signal f.toState i) (a : ¬Back f.toState n) :
    Parallax.critical R≤Compass.price i := by
  have m := (Pocket.fits_iff Pocket.capacities).mp (Pocket.necessary box h)
  obtain z|⟨u,v,w⟩ := Parallax.accounted i
  · exact Nat.le_trans (Parallax.antitone m) z
  obtain ⟨r,q,b,e⟩ := SpanRay.normalize f.toState i
  have x := h.change r q
  rw [e] at x
  exfalso
  apply a
  refine ⟨_,u,by omega,undo (r:=r) (v:=q) ?_⟩
  rw [e,placed_at x,w]
  rfl

theorem white (d : Evidence) (box : Bounded f.toState R)
    (u : f.black.length≤C) (l : toll R C≤n) (w : readColor f.toState 0=false) :
    plainTest R C n (steps f.toState n)=true ↔ Immediate f.toState := by
  rw [plainTest,←w,complete]
  exact recognizes d.chart d.dots box u l

theorem guess (d : Evidence) (box : Bounded f.toState R) (nd : f.black.Nodup)
    (u : f.black.length≤C) (l : toll R C≤n) (time : 92<n)
    (away : ¬Back f.toState n) (low : C<Parallax.critical R) :
    plainTest R C n (steps f.toState n)=true ↔ Immediate f.toState := by
  cases e : readColor f.toState 0 with
  | false => exact white d box u l e
  | true =>
    constructor
    · intro a
      have y := Parallax.clean_count e
      rw [←Parallax.clean_steps nd e away,white d (Parallax.clean_box box)
        (by omega) l (Parallax.clean_white nd)] at a
      obtain ⟨i,h⟩ := a
      have z := charged time (Parallax.clean_box box) h (Parallax.clean_skip nd e away)
      have x := Parallax.charge_upper h
      omega
    rintro ⟨i,h⟩
    have z := charged time box h away
    have x := Parallax.charge_black h e
    omega

#print axioms loop_spec
#print axioms charged
#print axioms white
#print axioms guess
end LangtonsAnt.Pigment.Tally
