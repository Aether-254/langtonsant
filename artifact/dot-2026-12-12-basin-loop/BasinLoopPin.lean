import BasinCapeSplit

/-!
# First appearances at the two lower contacts

Signed heights describe occupancy only. The first two white turns
come in opposite orders for the two signs. We record the precise
first time the upper of the two signed levels is queried, since
this rules out a spurious approach to the returning square.
-/
namespace LangtonsAnt.Basin.Loop
open Grid Cape

def Pose (s : State) (i : Nat) (X y : Int) := (run s i).pos=(X,y)

structure Pin (s : State) (q : Bool) (X y : Int) (i : Nat) : Prop where
  here : Pose s i X (sign q y)
  once : Once s q X y
  white : readColor s i=false
  east : Pose s (arm q i) (X+1) (sign q y)
  upper : Pose s (leg q i) X (sign q (y+1))
  back : Pose s (leg q (leg q i)) (X+1) (sign q (y+1))
  bright : readColor s (leg q i)=false
  early : ∀ j, Pose s j X (sign q (y+1)) → leg q i≤j

variable {s : State} {q : Bool} {X y z : Int} {i j : Nat}

theorem Pose.pos (h : Pose s i X y) (hs : s.pos.1<X) : 0<i := by
  apply Nat.pos_of_ne_zero
  intro hh
  subst i
  change s.pos=(X,y) at h
  rw [h] at hs
  exact Int.lt_irrefl _ hs

theorem virgin (hs : s.pos.1<X) (hc : Clear s X) (h : Pose s j X y) :
    ∃ i, i≤j ∧ 0<i ∧ Pose s i X y ∧ readColor s i=false := by
  obtain ⟨i,hi,hp,hm⟩ := Spray.first_time (fun k => Pose s k X y) h
  have hf : Ripple.Fibre.Fresh s i := fun k hk he => hm k hk (he.trans hp)
  refine ⟨i,hi,hp.pos hs,hp,?_⟩
  rw [Oblique.Clock.Ink.First.ink hf]
  exact hc _ (by rw [show (run s i).pos=(X,y) from hp];exact Int.le_refl _)

theorem pin (e : Single s q X y) (h : Pose s i X (sign q y)) : Pin s q X y i := by
  have hs := e.edge.side
  have hc := e.edge.blank
  have hl : ¬At s q X (y-1) := fun hp => by have := e.interval hp;omega
  have hw : ¬At s q (X-1) y := fun hp => by have := e.previous hp;omega
  have ho := low_once (show s.pos≠(X,sign q y) by intro hh;rw [hh] at hs;dsimp at hs;omega) hl hw
  have hw' : ¬At s q (X-1) (y+1) := fun hp => by have := e.previous hp;omega
  obtain ⟨he,hv⟩ := legs (h.pos hs) h e.origin hl hw
  have hh : Pose s (leg q i) X (sign q (y+1)) := hv
  have ha : arm q (leg q i)=i := by have := h.pos hs;cases q <;> simp [arm,leg] <;> omega
  have hn : Once s q (X-1) (y+1) := fun j _ hj _ => False.elim (hw' ⟨j,hj⟩)
  obtain ⟨hb,hu⟩ := elbow hs hc e.origin ho hn (hh.pos hs) hv (by rw [ha];exact h)
  obtain ⟨j,_,_,hj,hf⟩ := virgin hs hc h
  refine ⟨h,ho,by rw [ho _ _ h hj,hf],he,hh,hu,hb,?_⟩
  intro k hk
  obtain ⟨m,hm,h₀,h₁,h₂⟩ := virgin hs hc hk
  rcases (choice h₀ h₁ e.origin).2 h₂ with hh|hh
  · have hi := ho _ _ hh h
    cases q <;> simp [leg,arm] at hi ⊢ <;> omega
  exact False.elim (hw' ⟨_,hh⟩)

theorem Pin.surrounded (p : Pin s q X y i) (e : Single s q X y) : 2≤i := by
  cases q
  · have h : Pose s (i-1) (X+1) (sign false y) := p.east
    have := e.edge.side
    have := h.pos (by omega)
    omega
  have h : Pose s (i-1) X (sign true (y+1)) := p.upper
  have := h.pos e.edge.side
  omega

theorem low_hit (e : Single s q X y) : ∃ i, Pin s q X y i := by
  obtain ⟨i,hi⟩ := e.low
  exact ⟨i,pin e hi⟩

theorem below (e : Single s q X y) (h : Tight s) (h₁ : At s q X (y+9)) :
    ¬At s q (X+1) (y-1) := by
  intro hp
  have := h.thin.signed hp ((e.mirror h).mp h₁)
  omega

end LangtonsAnt.Basin.Loop
