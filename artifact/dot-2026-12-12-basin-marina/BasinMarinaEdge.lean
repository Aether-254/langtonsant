import BasinQuayReport

/-!
# A rank interval without endpoint assumptions

Only the lower empty rim is retained. Outside occupancy on
the rank itself is arbitrary. On an occupied subinterval the
same two junctions are available at each tip, including its ends.
-/
namespace LangtonsAnt.Basin.Marina
open Grid Gulf Pier Jetty Buoy Quay

structure Rim (s : State) (q : Bool) (A B r : Int) : Prop where
  start : s.pos.1<A-1
  blank : Clear s (A-1)
  order : A≤B
  empty : ∀ t, A-2≤t → t≤B → ¬At s q t (r-t-1)

structure Run (s : State) (q : Bool) (x r : Int) (m : Nat) : Prop where
  rim : Rim s q x (x+m) r
  active : ∀ t, x≤t → t<x+m → At s q t (r-t)

variable {s : State} {q : Bool} {A B C D x y r t : Int} {m : Nat}

theorem Rim.restrict (h : Rim s q A B r) (a : A≤C) (b : C≤D) (d : D≤B) :
    Rim s q C D r := by
  have := h.start
  exact ⟨by omega,fun p hp => h.blank _ (by omega),b,
    fun _ u v => h.empty _ (by omega) (by omega)⟩

theorem Run.chain (h : Run s q x r m) : Chain s q x r m :=
  ⟨h.rim.start,h.rim.blank,fun _ u v => h.rim.empty _ (by omega) (by omega),h.active⟩

theorem Run.expose (h : Run s q x r m) (l : x≤t) (u : t≤x+m) :
    Exposed s q t (r-t) := by
  have := h.rim.start
  refine ⟨by omega,fun p hp => h.rim.blank _ (by omega),h.rim.empty _ (by omega) u,?_,?_⟩
  · rw [show r-t=r-(t-1)-1 by omega]
    exact h.rim.empty _ (by omega) (by omega)
  rw [show r-t+1=r-(t-2)-1 by omega]
  exact h.rim.empty _ (by omega) (by omega)

theorem Run.tip (h : Run s q x r m) (l : x≤t) (u : t<x+m) :
    Tip s q t (r-t) := by
  refine ⟨h.expose l (by omega),?_,h.active _ l u⟩
  rw [show r-t-1=r-(t+1) by omega]
  exact h.expose (by omega) (by omega)

theorem outer (hs : s.pos.1<x) (h : Twice s q x y) :
    At s q x (y+1) ∨ At s q (x+1) y := by
  apply Classical.byContradiction
  intro hn
  have back (t z) : At s (!q) t (-z) ↔ At s q t z := by
    cases q <;> simp [At,sign]
  have once : Cape.Once s (!q) x (-y) := by
    apply Inlet.east_once hs
    · rw [show -y-1= -(y+1) by omega]
      exact fun p => hn (.inl ((back _ _).mp p))
    exact fun p => hn (.inr ((back _ _).mp p))
  obtain ⟨i,j,ne,u,v⟩ := h
  apply ne
  apply once i j <;> cases q <;> simp [Touch,sign] at u v ⊢ <;> assumption

end LangtonsAnt.Basin.Marina
