import BasinShelfPulse

/-!
# If the low endpoint is delayed, so is its adjacent contact

A prefix containing the second-lowest signed level but not the low
one would give the wrong tag at its first visit. The opposite high
endpoint, if present, comes with the three other upper contacts,
all before the terminal observation.
-/
namespace LangtonsAnt.Basin.Cone.Shelf
open Grid

variable {s : State} {N : Nat} {X y z : Int} {q : Bool}

theorem Sample.seen (h : Sample s N q X y) : At s q X y := by
  obtain ⟨i,_,hi⟩ := h
  exact ⟨i,hi⟩

theorem second (e : Cape.Single s q X y) (he : X+12≤(run s N).pos.1)
    (hu : Sample s N q X (y+1)) : Sample s N q X y := by
  apply Classical.byContradiction
  intro hn
  have hm := mark hu e.edge.side e.edge.blank he
    (by rw [show y+1-1=y by omega];exact hn)
    (fun h => by have := e.previous h.seen;omega)
  have ha := e.origin
  cases q <;> simp [Mark,sign] at hm ha <;> omega

theorem twin (e : Cape.Single s q X y) (he : X+12≤(run s N).pos.1)
    (hu : Sample s N q X (y+9)) : Sample s N q (X+1) (y+9) := by
  apply Classical.byContradiction
  intro hn
  have hm := corner hu e.edge.side e.edge.blank he
    (.inr ⟨fun h => by have := e.interval h.seen;omega,hn⟩)
  have ha := e.origin
  cases q <;> simp [Mark,sign] at hm ha <;> omega

theorem vertical (hs : s.pos.1<X) (he : X+1<(run s N).pos.1)
    (hp : Sample s N q X z) (hn : ¬Sample s N q X (z+1)) :
    Sample s N q X (z-1) := by
  obtain ⟨i,hi,hu⟩ := hp
  have h0 : i≠0 := by intro e;rw [e,run_zero] at hu;rw [hu] at hs;exact Int.lt_irrefl _ hs
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  let d := (run s (t+1)).dir
  have hin : move (run s t).pos d=(X,sign q z) := hu
  have hout : (run s (t+1+1)).pos=move (X,sign q z) (turn (readColor s (t+1)) d) :=
    congrArg (fun p => move p (turn (readColor s (t+1)) d)) hu
  have hh : t+1+1<N := by
    by_cases h₀ : t+1+1=N
    · rw [←h₀,hout] at he
      cases hd : turn (readColor s (t+1)) d <;> simp [hd,move] at he <;> omega
    omega
  apply Classical.byContradiction
  intro hb
  have ne (a) (h : ¬Sample s N q X a) : (run s t).pos≠(X,sign q a) ∧
      (run s (t+1+1)).pos≠(X,sign q a) := ⟨fun e => h ⟨_,by omega,e⟩,fun e => h ⟨_,hh,e⟩⟩
  have h₀ := ne _ hb
  have h₁ := ne _ hn
  rw [hout] at h₀ h₁
  cases q <;> cases hd : d <;> cases hc : readColor s (t+1) <;>
    simp [hd,hc,sign,turn,Direction.left,Direction.right,move,Prod.ext_iff] at hin h₀ h₁ <;>
    omega

theorem rectangle (ht : Cape.Tight s) (e : Cape.Single s q X y)
    (he : X+12≤(run s N).pos.1) (hu : Sample s N q X (y+9)) :
    Sample s N q (X+1) (y+9) ∧ Sample s N q X (y+8) ∧ Sample s N q (X+1) (y+8) := by
  have hh := twin e he hu
  have hs := e.edge.side
  rw [show y+8=y+9-1 by omega]
  exact ⟨hh,vertical hs (by omega) hu (fun h => by have := e.interval h.seen;omega),
    vertical (by omega) (by omega) hh (fun h => by have := ht.thin.signed e.flank h.seen;omega)⟩

end LangtonsAnt.Basin.Cone.Shelf
