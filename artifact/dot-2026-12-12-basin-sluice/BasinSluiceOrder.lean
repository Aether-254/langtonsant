import BasinSluicePair

/-!
# No earlier appearance of the penultimate peak

Within the second component before the first low, the signed
abscissa is strictly decreasing. Hence its last peak repeats
the very first query of the first component, and all other
participating peaks of the second component are new.
-/
namespace LangtonsAnt.Basin.Sluice
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Cove

variable {s : State} {q : Bool} {r x y z : Int} {m n d u i j k t : Nat}

theorem Pair.down (a : Pair s q x r m d u k) (l : d<i) (e : EvenLayer s q x r m i)
    (g : i<j) (b : j≤k) (w : EvenLayer s q x r m j) :
    sign q (run s j).pos.1 < sign q (run s i).pos.1 := by
  have v := a.find l e
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have ne : i+1≠j := by
      intro h
      have p := (a.event.before e (by omega)).2.2
      have t := (a.event.before w (by omega)).2.2
      have := rank_step s q i
      rw [←h] at t
      omega
    have prev := a.latch (by omega) w
    have h := a.event.step (i:=j-2) (by omega) prev (by rw [show j-2+2=j by omega];exact w)
    rw [show j-2+2=j by omega] at h
    by_cases p : j-2=i
    · rwa [p] at h
    exact Int.lt_trans h (ih (j-2) (by omega) (by omega) (by omega) prev)

theorem Pair.repeat (a : Pair s q x r m d u k) :
    (run s d).pos=(run s k).pos := by
  obtain ⟨i,e,v,_,t⟩ := a.event.lift
  have h := a.early.2 _ v
  by_cases b : d=i
  · rwa [b]
  have p := a.down (by omega) v e (Nat.le_refl k) a.last
  rw [t] at p
  exact False.elim (Int.lt_irrefl _ p)

theorem Pair.first (a : Pair s q x r m d u k) (l : d<i)
    (e : EvenLayer s q x r m i) (w : i<k) : readColor s i=false := by
  have v : Ripple.Fibre.Fresh s i := by
    intro j b g
    have t : EvenLayer s q x r m j := by
      unfold EvenLayer rank at e ⊢
      rwa [g]
    have h := a.early.2 _ t
    by_cases z : j=d
    · subst j
      have p := a.down l e w (Nat.le_refl k) a.last
      rw [←a.repeat,g] at p
      exact Int.lt_irrefl _ p
    have p := a.down (by omega) t b (Nat.le_of_lt w) e
    rw [g] at p
    exact Int.lt_irrefl _ p
  rw [Oblique.Clock.Ink.First.ink v]
  have := (a.event.before e (by omega)).1
  exact a.event.link.chain.blank _ (by omega)

end LangtonsAnt.Basin.Sluice
