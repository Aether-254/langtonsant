import BasinConeFar
import BasinGridEscape

/-!
# A uniform ceiling and a final ridge

The forward inequality alone ensures that a level cannot fall by more
than eight, regardless of how far east we look. The transverse frame
bounds a cofinal sequence above. We may therefore take a genuine
maximum over the east side and obtain a permanent eight-span band
beyond *its* column. This is a spatial statement before east_final.
-/
namespace LangtonsAnt.Basin.Cone
open Grid

def Slope (s : State) (q : Bool) (A : Int) : Prop :=
  ∀ ⦃x y z t⦄, A≤x → x≤t → At s q x y → At s q t z → x+y≤t+z+8

def Law : Prop :=
  ∀ {s : State}, FiniteSupport s.board → East s → Thin s 8 →
    ∀ q, ∃ A, Reach s A q

variable {s : State} {A B : Int} {q : Bool}

theorem Law.slope (l : Law) (hf : FiniteSupport s.board) (he : East s)
    (ht : Tight s) (q : Bool) : ∃ A, Slope s q A := by
  obtain ⟨a,h⟩ := l hf he ht.thin q
  obtain ⟨b,hb,hc⟩ := DiagonalStrip.fresh_east_cut hf
  have hr : Reach s (max a b) q := fun _ _ hx hy => h (by omega) hy
  exact ⟨max a b,fun _ _ _ _ =>
    hr.slope ht.thin (by omega) (fun p hp => hc _ (by omega))⟩

theorem Far.ceiling (h : Far s q) (hh : Slope s q A)
    (hr : Slope (rotateState (Grid.roll q) s) (!q) B) :
    ∃ H, ∀ x y, A≤x → At s q x y → x+y≤H := by
  obtain ⟨a,b,ha,hb,hu⟩ := h (max A B)
  refine ⟨a+b+16,?_⟩
  intro x y hx hy
  obtain ⟨t,z,ht,hz,hv⟩ := h (max x (-b))
  have h0 := hh hx (by omega : x≤t) hy hv
  have h1 := hr (by omega : B≤ -b) (by omega : -b≤ -z)
    (transverse.mpr hu) (transverse.mpr hv)
  omega

theorem Far.ridge (h : Far s q) (hh : Slope s q A)
    (hr : Slope (rotateState (Grid.roll q) s) (!q) B) :
    ∃ X L, ∀ x y, X≤x → At s q x y → L≤x+y ∧ x+y≤L+8 := by
  obtain ⟨H,hH⟩ := h.ceiling hh hr
  let P := fun n : Nat => ∃ x y, A≤x ∧ At s q x y ∧ n=(H-(x+y)).toNat
  obtain ⟨a,b,ha,_,hu⟩ := h A
  obtain ⟨n,⟨x,y,hx,hy,hn⟩,hm⟩ := exists_first_nat P ⟨_,a,b,ha,hu,rfl⟩
  refine ⟨x,x+y-8,?_⟩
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
      B≤height q (run s n).pos ∧ height q (run s n).pos≤B+8 := by
  obtain ⟨q,hq⟩ := h.far he
  obtain ⟨_,hh⟩ := l.slope hf he h q
  obtain ⟨_,hr⟩ := l.slope (finiteSupport_rotate hf _) hq.turn (h.rotate _) (!q)
  obtain ⟨X,B,hb⟩ := hq.ridge hh hr
  obtain ⟨T,ht⟩ := east_final (X:=X) (B:=B) (q:=q) he
    (fun x y hx hy => by have := hb x y hx hy;omega)
  refine ⟨q,B,T,?_⟩
  intro n hn
  exact hb _ _ (ht n hn) (by rw [At,sign_twice];exact ⟨n,rfl⟩)

end LangtonsAnt.Basin.Cone
