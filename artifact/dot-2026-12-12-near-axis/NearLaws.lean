import NearGeometry
import AxialEight
import TenProof
import Structural100FreshWedge

/-!
# Three aligned barriers and aperture placement

Use coordinates after a quarter-turn: advancing east by D columns
corresponds to advancing south by D rows. The parity conventions of
the three existing checked barriers differ by the parity of H.
-/

namespace LangtonsAnt.NearAxis

def Barrier (H D : Int) : Prop :=
  ∀ {X B : Int} {s : State} {n : Nat}, s.pos.1<X →
    (∀ p : Point, X≤p.1 → s.board p=false) →
    (X+B+H+1)%2=axisParity s →
    (∀ t, t<n → X≤(run s t).pos.1 → (run s t).pos.1<X+D →
      B≤(run s t).pos.2 ∧ (run s t).pos.2<B+H) →
    (run s n).pos.1<X+D

theorem eight : Barrier 8 7 := by
  intro X B s n hs hw hp hi
  apply AxialWindow.prefix_barrier (B:=B) AxialWindow.Eight.safe hs
    (fun p h => hw p h.1) (by omega)
  intro t ht hl hr
  have := hi t ht hl hr
  omega

theorem nine : Barrier 9 11 := by
  intro X B s n hs hw hp hi
  apply AxialNine.prefix_barrier (B:=B) AxialNine.Generated.safe hs
    (fun p h => hw p h.1) (by omega)
  intro t ht hl hr
  have := hi t ht hl hr
  omega

theorem ten : Barrier 10 20 := by
  intro X B s n hs hw hp hi
  exact AxialTen.Certified.aligned (B:=B) hs (fun p h _ _ _ => hw p h) (by omega) hi

/-- Place the excluded cell (u,Y) on a required parity class. On that
sublattice x = p+2k+y, so the two free coefficients are 2a and a+b.
The last attainable level below the strip is at most their gcd away. -/
theorem placement {a b : Int} (ha : 0<a) (hb : 0≤b) (L Y₀ p : Int) :
    ∃ u Y : Int, Y≤Y₀ ∧ (u+Y)%2=p%2 ∧
      L-gap a b≤a*u+b*Y ∧ a*u+b*Y<L := by
  obtain ⟨Z,Y,hy,hl,hu⟩ := FreshWedge.place (a:=2*a) (b:=a+b)
    (by omega) (by omega) (L-a*p) Y₀
  refine ⟨p+2*(Z-1)+Y,Y,hy,by omega,?_⟩
  rw [shift_level]
  unfold gap
  omega

end LangtonsAnt.NearAxis
