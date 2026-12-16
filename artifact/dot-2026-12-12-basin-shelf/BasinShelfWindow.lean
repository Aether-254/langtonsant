import BasinShelfWalk

/-!
# A finite-time predecessor or a vertical gap inside the shelf

An arbitrary initial coloring is allowed outside the queried white
region. With a first crossing as the terminal observation, it suffices
to start white on the queried sites in the twelve-column window.
-/
namespace LangtonsAnt.Basin.Cone.Shelf
open Grid Spray

def Fresh (s : State) (N : Nat) (X : Int) :=
  ∀ i, i<N → X≤(run s i).pos.1 → s.board (run s i).pos=false

def Nearby (s : State) (N : Nat) (q : Bool) (X y : Int) :=
  ∃ z, Sample s N q (X-1) z ∧ z≤y+2

variable {s : State} {N : Nat} {X y : Int} {q : Bool}

theorem alternative (tab : Closed 8 q) (hs : s.pos.1<X) (hc : Clear s X)
    (he : X+12≤(run s N).pos.1) (hy : Sample s N q X y) :
    Nearby s N q X y ∨ Gap s N X := by
  by_cases hg : Gap s N X
  · exact .inr hg
  left
  apply Classical.byContradiction
  intro hn
  have ht := narrow_of_no_gap hg
  obtain ⟨b,hb,hle,hm⟩ := ht.low hy
  apply reject tab ht he (ht.edge hs hc he hb hm _)
  intro c hv
  exact Int.le_of_not_gt fun hh => hn ⟨c,hv,by omega⟩

theorem Fresh.same (h : Fresh s N X) (i : Nat) (hi : i≤N) :
    (run s i).pos=(run (Spray.Erased s X) i).pos := by
  have hh (j) (hj : j<N) : s.board (run s j).pos=(Spray.Erased s X).board (run s j).pos := by
    unfold Spray.Erased
    dsimp only
    split
    · exact h _ hj (by assumption)
    rfl
  exact (Spray.replay (s:=s) (b:=Spray.Erased s X) rfl rfl hh i hi).1

theorem sampled (tab : Closed 8 q) (hs : s.pos.1<X) (hc : Fresh s N X)
    (he : X+12≤(run s N).pos.1) (hy : Sample s N q X y) :
    Nearby s N q X y ∨ Gap s N X := by
  have he' : X+12≤(run (Spray.Erased s X) N).pos.1 := by
    rwa [←hc.same N (Nat.le_refl _)]
  have hy' : Sample (Spray.Erased s X) N q X y := by
    obtain ⟨i,hi,hp⟩ := hy
    exact ⟨i,hi,(hc.same i (by omega)).symm.trans hp⟩
  rcases alternative (s:=Spray.Erased s X) tab hs (clean s X) he' hy' with ⟨z,⟨i,hi,hp⟩,hz⟩|⟨i,j,hi,hj,hp⟩
  · exact .inl ⟨z,⟨i,hi,(hc.same i (by omega)).trans hp⟩,hz⟩
  exact .inr ⟨i,j,hi,hj,by rw [hc.same i (by omega),hc.same j (by omega)];exact hp⟩

theorem first_window (tab : Closed 8 q) (hs : s.pos.1<X) (he : First s (X+12) N)
    (hc : ∀ i, i<N → X≤(run s i).pos.1 → (run s i).pos.1<X+12 →
      s.board (run s i).pos=false)
    (hy : Sample s N q X y) : Nearby s N q X y ∨ Gap s N X :=
  sampled tab hs (fun i hi hx => hc i hi hx (he.2 i hi)) (Int.le_of_eq he.1.symm) hy

end LangtonsAnt.Basin.Cone.Shelf
