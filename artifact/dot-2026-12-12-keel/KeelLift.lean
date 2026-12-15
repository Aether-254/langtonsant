import KeelFrame

/-!
# Transport both the shield and the exact lag across an arbitrary prefix
-/
namespace LangtonsAnt.Pigment.Keel
open Fourteen Dock Graft Seal Fuse
set_option maxHeartbeats 750000
variable {u f g : FiniteState} {k n K t : Nat} {r : Direction} {Y : Int}

theorem latched (h : latch (u.run n)=true) :
    Signal (run u.toState n) 0 := by
  have a := (entered h).1
  rw [FiniteState.toState_run] at a
  intro j
  have e := a.reads j
  rw [rotate_readColor] at e
  exact e.trans (congrArg hue (Nat.zero_add j).symm)

theorem traces (a : Template u) (old : Palette.radius f≤K)
    (z : Exit f.toState K t r Y) (b : latch (u.run n)=true) :
    Signal (run (attach f u K r Y).toState (t+n)) 0 := by
  intro j
  have e := latched b j
  have c := a.colors old z (n+j)
  unfold readColor at e c ⊢
  rw [←run_add] at e
  rw [←run_add,Nat.add_assoc]
  exact c.trans e

theorem clocked (h : Signal (run g.toState k) 0) :
    ∃ v, DiagonalDrift v ∧ HighwayFrom g.toState k 104 v ∧
      StandardHighwayFrom g.toState (k+102) v := by
  have p : Signal (g.run k).toState 0 := by rwa [FiniteState.toState_run]
  obtain ⟨v,d,m⟩ := p.highway
  rw [FiniteState.toState_run] at m
  have l : HighwayFrom g.toState k 104 v := by
    intro i a
    obtain ⟨j,rfl⟩ := Nat.le.dest a
    simpa only [←run_add,Nat.add_assoc] using m j (Nat.zero_le _)
  refine ⟨v,d,l,fun i w => l i (by omega),?_⟩
  intro j
  have y := h (102+j)
  change readColor (run g.toState k) (102+j)=hue (0+(102+j)) at y
  unfold readColor at y ⊢
  rw [←run_add] at y
  rw [Nat.add_assoc,y,hue,standardColor_eq_certifiedColor]
  unfold certifiedColor
  rw [show (0+(102+j)+2)%104=j%104 by omega]

theorem shield (a : Template u) (old : Palette.radius f≤K)
    (z : Exit f.toState K t r Y) :
    Protected (run (attach f u K r Y).toState t) := by
  let g := attach f u K r Y
  have h : Exit g.toState K t r Y := z.copied (a.keep z)
  have e : eastify (run g.toState t).dir = r := by
    have q := h.heading
    cases r <;> cases v : (run g.toState t).dir <;> rw [v] at q <;> cases q <;> rfl
  intro j
  change along (run g.toState t).dir _ ≤ along (run g.toState t).dir _
  rw [along,along,e,h.edge,←run_add]
  have x := a.protected old z j
  exact x

#print axioms latched
#print axioms traces
#print axioms clocked
#print axioms shield
end LangtonsAnt.Pigment.Keel
