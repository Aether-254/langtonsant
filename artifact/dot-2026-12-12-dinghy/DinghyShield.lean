import DinghyTest

/-!
# An infinite set of invisible sites and a last-mark swap

Every point on the height H−1 line outside the finite rear
receipt was missed on the original prefix and is missed forever
by the edited launch. A single such point can be substituted for
the second edit while keeping exact count.
-/
namespace LangtonsAnt.Pigment.Dinghy
open Palette Ledger
open Buoy (place place_inj)
open Skiff (FirstAt High edit)
set_option maxHeartbeats 860000
variable {f g : FiniteState} {r : Direction} {o p q : Point} {t n : Nat}

theorem shadow (z : High f t r o) (h : Skiff.Need (Sluice.profile f.toState t r o))
    (y : weight p= -1) (m : p∉Skiff.rear) :
    ∀ i, (run (edit f r o).toState i).pos≠place r o p := by
  intro i e
  by_cases b : i<t
  · rw [(z.same.pose (Nat.le_of_lt b)).1] at e
    by_cases a : i+1=t
    · obtain ⟨j,u,l⟩ := z.record.last
      rw [show j=i by omega] at l
      exact m ((place_inj (l.symm.trans e)) ▸ (by decide : (-1,0)∈Skiff.rear))
    have v := z.record.arrival (by have w := z.margin;omega)
    have w := v.one (i:=i) (by omega)
    rw [(Inlet.here ..).mp e,y] at w;omega
  obtain ⟨j,rfl⟩ := Nat.le.dest (Nat.le_of_not_lt b)
  rw [z.positions (z.exact_tape.mp h) j] at e
  have w := (Skiff.checked.safe j).1
  rw [place_inj e] at w
  exact (Int.not_le_of_gt (by omega : weight p<0)) (w.resolve_right m)

theorem switch (x : g.pos=f.pos) (d : g.dir=f.dir)
    (u : FirstAt f n p) (v : ∀ i<n, (run f.toState i).pos≠q)
    (h : ∀ a, a≠p → a≠q → (a∈g.black ↔ a∈f.black))
    (y : p∈f.black) (z : p∉g.black) :
    Match f g n ∧ readColor f.toState n=true ∧ readColor g.toState n=false := by
  have a : Match f g n := by
    refine ⟨x,d,?_⟩
    apply (Fuse.cylinder (s:=g.toState) (t:=f.toState) x d).mpr
    exact fun i l => decide_eq_decide.mpr (h _ (u.2 i l) (v i l))
  refine ⟨a,?_,?_⟩
  · rw [readColor,u.1,board_unchanged_of_avoids f.toState _ _ u.2]
    exact decide_eq_true y
  rw [readColor,(a.pose (Nat.le_refl _)).1,u.1,board_unchanged_of_avoids]
  · exact decide_eq_false z
  intro i b
  rw [(a.pose (Nat.le_of_lt b)).1]
  exact u.2 i b

#print axioms shadow
#print axioms switch
end LangtonsAnt.Pigment.Dinghy
