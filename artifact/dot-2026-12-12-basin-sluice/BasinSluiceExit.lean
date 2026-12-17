import BasinSluiceGap

/-!
# Closing the two possible transfers

With two available starts the peak preceding the repeat is
being read for the first time. Its next visit, on exit from the
low square, must be black. That turn sends the ant back to the
internal approach hub, where another black turn is impossible.
-/
namespace LangtonsAnt.Basin.Sluice
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Cove

variable {s : State} {q : Bool} {r x y z : Int} {m n d u i j k t : Nat}

theorem Pair.back (a : Pair s q x r m d u k) (h : 2≤m) :
    EvenLayer s q x r m (k-2) ∧ readColor s (k-2)=false ∧
    (run s (k-2)).pos=(run s (k+6)).pos := by
  have b := a.less
  have g := a.no_gap h
  have v := a.latch g a.last
  have w := a.first (by omega) v (by omega)
  have p := a.event.before v (by omega)
  have e := square a.event a.last
  have t := (outgoing a.event v (by omega)).2
  rw [show k-2+1=k-1 by omega] at t
  exact ⟨v,w,location (p.2.2.trans e.1.symm) (by omega)⟩

theorem Pair.dark (a : Pair s q x r m d u k) (h : 2≤m) : readColor s (k+6)=true := by
  obtain ⟨p,f,e⟩ := a.back h
  cases c : readColor s (k+6)
  · obtain ⟨j,l,b,t,v⟩ := between f c e (by omega)
    have lo := a.less
    have hi := a.bound
    have early := (a.event.before p (by omega)).2.2
    have same_rank : rank s q j=r+2 := (congrArg (height q) t).trans early
    have next_rank := (a.internal h).2.2
    have last_rank := (loop a.event a.last).2.2.2.2.1
    have w := launch a.event
    rcases show j=k-1 ∨ j=k ∨ j=k+1 ∨ j=k+2 ∨ j=k+3 ∨ j=k+4 ∨ j=k+5 by omega with
      rfl|eq|rfl|rfl|rfl|rfl|rfl
    · omega
    · subst j
      have q' := a.event.step (i:=k-2) (by omega) p
        (by rw [show k-2+2=k by omega];exact a.last)
      rw [show k-2+2=k by omega,t] at q'
      exact False.elim (Int.lt_irrefl _ q')
    · rw [w.first] at v;contradiction
    · rw [w.low] at v;contradiction
    · rw [w.third] at v;contradiction
    · rw [w.back] at v;contradiction
    omega
  rfl

theorem Pair.exit (a : Pair s q x r m d u k) (h : 2≤m) : False := by
  have lo := a.less
  have hi := a.bound
  have cell := a.internal h
  have v := a.latch (a.no_gap h) a.last
  have before : readColor s (k-1)=true := by
    have z := legs a.event cell
    rw [show k-1-1=k-2 by omega,show k-1+1=k by omega] at z
    cases c : readColor s (k-1)
    · rw [c] at z
      exact False.elim (z.mpr a.last v)
    rfl
  have t := (square a.event a.last).2.2 (a.dark h)
  have after : readColor s (k+7)=true := by
    have z := legs a.event (same cell t)
    rw [show k+7-1=k+6 by omega,show k+7+1=k+8 by omega] at z
    cases c : readColor s (k+7)
    · rw [c] at z
      exact False.elim (z.mpr (a.bridge h).2 (a.bridge h).1)
    rfl
  obtain ⟨j,l,b,z,_⟩ := between before after t.symm (by omega)
  have rank_j := (same cell z).2.2
  have p := (a.event.before a.last (by omega)).2.2
  have w := loop a.event a.last
  rcases show j=k ∨ j=k+1 ∨ j=k+2 ∨ j=k+3 ∨ j=k+4 ∨ j=k+5 ∨ j=k+6 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

end LangtonsAnt.Basin.Sluice
