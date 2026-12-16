import BasinCapeSingle

/-!
# Coupled high contacts at a tight edge

The low contact is exposed on its western side. In the next column
there are two compulsory low sites. At signed height nine above the
low contact the two columns agree: an unpaired high point would have
the wrong checkerboard tag for a white first visit. In the paired
case four further sites are compulsory. These are facts about the
actual full trace, not assumptions about the order of the queries.
-/
namespace LangtonsAnt.Basin.Cape
open Grid Cone

variable {s : State} {q : Bool} {X y z : Int}

theorem reversed : At s (!q) X (-y) ↔ At s q X y := by
  cases q <;> simp [At,sign]

theorem rise (hs : s.pos.1<X) (hp : At s q X y)
    (hb : ¬At s q X (y-1)) : At s q X (y+1) := by
  obtain ⟨i,hi⟩ := hp
  have h0 : i≠0 := by intro he;rw [he,run_zero] at hi;rw [hi] at hs;exact Int.lt_irrefl _ hs
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  let d := (run s (t+1)).dir
  have hin : move (run s t).pos d=(X,sign q y) := hi
  have hout : (run s (t+1+1)).pos=move (X,sign q y) (turn (readColor s (t+1)) d) := by
    change move (run s (t+1)).pos _=_
    exact congrArg (fun p => move p (turn (readColor s (t+1)) d)) hi
  apply Classical.byContradiction
  intro hn
  have ne (a) (h : ¬At s q X a) : (run s t).pos≠(X,sign q a) ∧
      (run s (t+1+1)).pos≠(X,sign q a) := ⟨fun e => h ⟨_,e⟩,fun e => h ⟨_,e⟩⟩
  have h₀ := ne _ hb
  have h₁ := ne _ hn
  rw [hout] at h₀ h₁
  cases q <;> cases hd : d <;> cases hc : readColor s (t+1) <;>
    simp [hd,hc,sign,turn,Direction.left,Direction.right,move,Prod.ext_iff] at hin h₀ h₁ <;>
    omega

theorem fall (hs : s.pos.1<X) (hp : At s q X y)
    (hb : ¬At s q X (y+1)) : At s q X (y-1) := by
  apply reversed.mp
  rw [show -(y-1)= -y+1 by omega]
  apply rise hs (reversed.mpr hp)
  rw [show -y-1= -(y+1) by omega]
  exact fun h => hb (reversed.mp h)

theorem Single.interval (e : Single s q X y) (h : At s q X z) : y≤z ∧ z≤y+9 := by
  have := e.edge.here _ h
  cases q <;> simp [base,sign] at this <;> omega

theorem Single.previous (e : Single s q X y) (h : At s q (X-1) z) : y+3≤z := by
  have := e.edge.west _ h
  cases q <;> simp [base,sign,gate] at this <;> omega

theorem Single.origin (e : Single s q X y) : Mark s q X y :=
  marked e.low e.edge.side e.edge.blank
    (.inl ⟨fun h => by have := e.interval h;omega,fun h => by have := e.previous h;omega⟩)

theorem Single.lower (e : Single s q X y) : At s q X (y+1) ∧ At s q (X+1) (y+1) := by
  have h := rise e.edge.side e.low (fun h => by have := e.interval h;omega)
  exact ⟨h,Cape.flank e.edge.side h (fun hh => by have := e.previous hh;omega)⟩

theorem Single.mirror (e : Single s q X y) (ht : Tight s) :
    At s q X (y+9) ↔ At s q (X+1) (y+9) := by
  have h₀ := e.origin
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have hm := marked h e.edge.side e.edge.blank
      (.inr ⟨fun hu => by have := e.interval hu;omega, hn⟩)
    cases q <;> simp [Mark,sign] at hm h₀ <;> omega
  intro h
  apply Classical.byContradiction
  intro hn
  have side := e.edge.side
  have hm : Mark s (!q) (X+1) (-(y+9)) := by
    apply marked (reversed.mpr h) (by omega) (fun p hp => e.edge.blank _ (by omega))
    left
    rw [show -(y+9)-1= -(y+10) by omega,show X+1-1=X by omega]
    exact ⟨fun hu => by have := ht.thin.signed e.flank (reversed.mp hu);omega,
      fun hu => hn (reversed.mp hu)⟩
  cases q <;> simp [Mark,sign] at hm h₀ <;> omega

theorem Single.upper (e : Single s q X y) (ht : Tight s) (h : At s q X (y+9)) :
    At s q (X+1) (y+9) ∧ At s q X (y+8) ∧ At s q (X+1) (y+8) := by
  have hh := (e.mirror ht).mp h
  have side := e.edge.side
  rw [show y+8=y+9-1 by omega]
  exact ⟨hh,fall side h (fun h => by have := e.interval h;omega),
     fall (by omega) hh (fun h => by have := ht.thin.signed e.flank h;omega)⟩

end LangtonsAnt.Basin.Cape
