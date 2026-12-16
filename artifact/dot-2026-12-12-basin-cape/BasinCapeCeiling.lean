import BasinCapeFar
import BasinGridEscape

/-!
# A cofinal ceiling for the weaker one-hit law

Only the two vertical step laws are used at once: q in the east
orientation and !q on the transverse quarter turn. The laws need
only hold when all axial spans are ≤9 in both coordinates.
-/
namespace LangtonsAnt.Basin.Cape
open Grid Cone

def Law : Prop :=
  ∀ {s : State}, FiniteSupport s.board → East s → Tight s →
    ∀ q, ∃ A, Lift s q A

variable {s : State} {A B : Int} {q : Bool}

theorem Law.slope (l : Law) (hf : FiniteSupport s.board) (he : East s)
    (ht : Tight s) (q : Bool) : ∃ A, Slope s q A := by
  obtain ⟨a,h⟩ := l hf he ht q
  obtain ⟨b,hb,hc⟩ := DiagonalStrip.fresh_east_cut hf
  have hl : Lift s q (max a b) := fun _ _ hx hy => h (by omega) hy
  exact ⟨max a b+1,hl.slope ht.thin (by omega) (fun p hp => hc _ (by omega))⟩

theorem ceiling (h : Far s q) (hh : Slope s q A)
    (hr : Slope (rotateState (Grid.roll q) s) (!q) B) :
    ∃ H, ∀ x y, A≤x → At s q x y → x+y≤H := by
  obtain ⟨a,b,ha,hb,hu⟩ := h (max A B)
  refine ⟨a+b+20,?_⟩
  intro x y hx hy
  obtain ⟨t,z,ht,hz,hv⟩ := h (max x (-b))
  have h0 := hh hx (by omega : x≤t) hy hv
  have h1 := hr (by omega : B≤ -b) (by omega : -b≤ -z)
    (transverse.mpr hu) (transverse.mpr hv)
  omega

theorem ridge (h : Far s q) (hh : Slope s q A)
    (hr : Slope (rotateState (Grid.roll q) s) (!q) B) :
    ∃ X L, ∀ x y, X≤x → At s q x y → L≤x+y ∧ x+y≤L+10 := by
  obtain ⟨H,hH⟩ := ceiling h hh hr
  let P := fun n : Nat => ∃ x y, A≤x ∧ At s q x y ∧ n=(H-(x+y)).toNat
  obtain ⟨a,b,ha,_,hu⟩ := h A
  obtain ⟨n,⟨x,y,hx,hy,hn⟩,hm⟩ := exists_first_nat P ⟨_,a,b,ha,hu,rfl⟩
  refine ⟨x,x+y-10,?_⟩
  intro t z ht hz
  have h0 := hh hx ht hy hz
  have h1 := hH x y hx hy
  have h2 := hH t z (by omega) hz
  have h3 : n≤(H-(t+z)).toNat := Nat.le_of_not_gt fun hg =>
    hm _ hg ⟨t,z,by omega,hz,rfl⟩
  omega

theorem Law.band (l : Law) (hf : FiniteSupport s.board)
    (he : East s) (h : Tight s) :
    ∃ (q : Bool) (B : Int) (T : Nat), ∀ n, T≤n →
      B≤height q (run s n).pos ∧ height q (run s n).pos≤B+10 := by
  obtain ⟨q,hq⟩ := h.far he
  obtain ⟨_,hh⟩ := l.slope hf he h q
  obtain ⟨_,hr⟩ := l.slope (finiteSupport_rotate hf _) hq.turn (h.rotate _) (!q)
  obtain ⟨X,B,hb⟩ := ridge hq hh hr
  obtain ⟨T,ht⟩ := east_final (X:=X) (B:=B) (q:=q) he
    (fun x y hx hy => by have := hb x y hx hy;omega)
  refine ⟨q,B,T,?_⟩
  intro n hn
  exact hb _ _ (ht n hn) (by rw [At,sign_twice];exact ⟨n,rfl⟩)

end LangtonsAnt.Basin.Cape
