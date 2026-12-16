import BasinInletBank

/-!
# Which sites in the west can meet the first permissible row?

If there is a contact at X−2, the exact high anchor has to be
in column X−1, at y+15. The cap then excludes the contact at X−1
and forces another at X−3. Conversely a contact at X−3 cannot
continue farther west and forces one at X−2.
-/
namespace LangtonsAnt.Basin.Inlet
open Reed Gulf Grid Cone

variable {s : State} {w : Nat} {q : Bool} {x a X y t : Int}

theorem edge_high (h : Cap s w) (hw : w≤11) (b : Sharp s w q x a X y)
    (p : At s q (X-2) (y+3)) : x=X-1 ∧ a=y+15 ∧
    ∀ z, At s q (X-1) z → y+15≤z+w := by
  have := b.first.right
  have := b.gap
  have he : x=X-1 := by
    by_cases hx : x≤X-2
    · have := b.first.charge (h.relax hw) hx (by omega) p
      omega
    omega
  refine ⟨he,by omega,?_⟩
  intro z hz
  rw [←he] at hz
  have := h.thin.signed hz b.first.start
  omega

theorem edge_pair (h : Cap s w) (hw : w≤11) (b : Sharp s w q x a X y)
    (u : Skirt s q X y) (hs : s.pos.1<X-3) :
    At s q (X-2) (y+3) ↔ At s q (X-3) (y+3) := by
  constructor
  · intro p
    apply Classical.byContradiction
    intro hn
    have e := Cape.flank (by omega : s.pos.1<X-2) p
      (by rw [show X-2-1=X-3 by omega];exact hn)
    rw [show X-2+1=X-1 by omega] at e
    have := (edge_high h hw b p).2.2 _ e
    omega
  intro p
  have e := Cape.flank hs p (fun hh => by have := u.close (by omega) hh;omega)
  rwa [show X-3+1=X-2 by omega] at e

theorem east_once (hs : s.pos.1<x) (hl : ¬At s q x (y-1))
    (he : ¬At s q (x+1) y) : Cape.Once s q x y := by
  have back (t z : Int) : At (rotateState .south s) (!q) (-t) z ↔ At s q t z := by
    simp only [At,Seen,rotate_run]
    apply exists_congr
    intro i
    cases q <;> simp [sign,rotateState,rotatePoint,Prod.ext_iff] <;> omega
  have hn : Cape.Once (rotateState .south s) (!q) (-x) y := by
    apply Cape.low_once
    · intro hu
      have := congrArg Prod.fst hu
      simp only [rotateState,rotatePoint] at this
      omega
    · exact fun h => hl ((back _ _).mp h)
    · rw [show -x-1= -(x+1) by omega]
      exact fun h => he ((back _ _).mp h)
  intro i j hi hj
  apply hn i j
  · rw [rotate_run];cases q <;> simp [rotateState,hi,rotatePoint,sign]
  rw [rotate_run];cases q <;> simp [rotateState,hj,rotatePoint,sign]

end LangtonsAnt.Basin.Inlet
