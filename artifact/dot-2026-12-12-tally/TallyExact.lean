import TallyKnown

/-!
# Lower bound against simultaneous side information

The two examples have the same initial count, head and heading.
Even an observer given all these fields, all sampled colors, and
all positions through move n cannot improve the threshold.
-/
namespace LangtonsAnt.Pigment.Tally
open Dial Meter Fuse SpanRay Compass
set_option maxHeartbeats 0
variable {R C n : Nat} {P : State → Prop}

theorem lower (d : Evidence) (eq : ∀ f : FiniteState, P f.toState ↔ Immediate f.toState)
    (h : Rich P R C n) : toll R C≤n := by
  obtain ⟨classify,ok⟩ := h
  by_cases l : toll R C≤n
  · exact l
  obtain ⟨c,f,g,u,w,b,x⟩ := pair d (by omega : 0<toll R C)
  have t := w.shorten (m:=n) (by omega)
  have e : steps f.toState n=steps g.toState n := by
    simp only [steps,List.map_inj_left,List.mem_range]
    exact fun k j => (t.motion k (by omega)).1
  have y := (ok f t.left (t.sizeL ▸ u) b).mpr ((eq f).mpr t.good)
  dsimp only at y
  rw [t.sizeL,←t.sizeR,t.pos,t.dir,t.agree,e] at y
  exact (t.bad ((eq g).mp ((ok g t.right (t.sizeR ▸ u) x).mp y))).elim

theorem add_read (h : ReadsOnly P R C n) : Rich P R C n := by
  obtain ⟨test,ok⟩ := h
  exact ⟨fun x => test x.2.2.2.1,ok⟩

theorem add_motion (h : Oriented P R C n) : Rich P R C n := by
  obtain ⟨test,ok⟩ := h
  exact ⟨fun x => test (x.2.2.1,x.2.2.2.2),ok⟩

theorem sharp (d : Evidence) (eq : ∀ f : FiniteState, P f.toState ↔ Immediate f.toState) :
    (ReadsOnly P R C n ↔ toll R C≤n) ∧
    (Oriented P R C n ↔ toll R C≤n) ∧
    (Rich P R C n ↔ toll R C≤n) := by
  have read (l : toll R C≤n) : ReadsOnly P R C n :=
    ⟨screen R C,fun f _ u b => (recognizes d.chart d.dots b u l).trans (eq f).symm⟩
  have pos (l : toll R C≤n) : Oriented P R C n :=
    ⟨fun x => motion R C n x.1 x.2,fun f _ u b => (motion_test d l b u).trans (eq f).symm⟩
  exact ⟨⟨fun h => lower d eq (add_read h),read⟩,
    ⟨fun h => lower d eq (add_motion h),pos⟩,
    ⟨lower d eq,fun l => add_read (read l)⟩⟩

#print axioms lower
#print axioms sharp
end LangtonsAnt.Pigment.Tally
