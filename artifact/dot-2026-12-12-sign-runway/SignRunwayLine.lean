import SignRunwayAxis

/-!
# A repeated edge followed by another four moves later

At the end of a consecutive repeated edge the two paths diverge
in opposite perpendicular directions. To meet again after three
more moves they must return to the original axis. For lag >4,
neither of the two subsequent aligned sites can go backwards.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway

open Bilateral Bilateral.Active Profiles Edge

variable {s z : State} {T U L W P i j k a b d n m r t u A B C D : Nat}
  {f g : Nat → Prop} {p : Point} {v : Point}

variable {b' : Bool} {q r' t' u' v' r₂ t₂ v₂ : Point}

theorem Five.recover (h : Five b' p q r' t' u' v') (g : Five b' p q r₂ t₂ u' v₂)
    (hd : r'≠r₂) : UnitStep b' q u' := by
  have hx := separate hd (h.two.parallel.symm.trans g.two.parallel)
  constructor
  · have := h.two.2
    have := g.two.2
    have := h.three.1
    have := g.three.1
    have := h.four.2
    have := g.four.2
    omega
  have := h.two.parallel
  have := h.three.2
  have := h.four.parallel
  omega

theorem UnitStep.line (h : UnitStep b' p q) (g : UnitStep b' q r') (hn : p≠r') :
    weight p + weight r' = 2*weight q := by
  have hh := separate hn (h.1.trans g.1)
  rw [Bool.not_not] at hh
  rw [weight_proj b' p,weight_proj b' q,weight_proj b' r']
  unfold UnitStep at h g
  omega

def val (s : State) (i : Nat) := weight (node s i)

theorem advance (hd : 4<d) (h : Double s i d) (g : Double s (i+4) d) :
    val s i + val s (i+4) = 2*val s (i+1) ∧
    val s (i+1) + val s (i+5) = 2*val s (i+4) := by
  have hu := along s i
  have hv := along s (i+d)
  have h₀ : node s (i+d) = node s i := h.1.same.symm
  have h₁ : node s (i+d+1) = node s (i+1) := by
    rw [show i+d+1=i+1+d by omega]
    exact h.2.same.symm
  have h₄ : node s (i+d+4) = node s (i+4) := by
    rw [show i+d+4=i+4+d by omega]
    exact g.1.same.symm
  rw [same_cell_same_axis s h₁,h₀,h₁,h₄] at hv
  have hx := hu.recover hv h.diverge
  exact ⟨hu.one.line hx (Ne.symm (h.1.clear (i+4) (by omega) (by omega))),
    hx.line hu.five (Ne.symm (h.2.clear (i+5) (by omega) (by omega)))⟩

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway
