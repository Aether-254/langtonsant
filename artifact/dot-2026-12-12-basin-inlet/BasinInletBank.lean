import BasinInletWind

/-!
# The signed three-level exclusion in the bounded branch

A recurring least level only bounds ranks *eventually*. Earlier
points may be below that floor, but for sufficiently far samples
their signed heights exceed the four levels at issue. A putative
rank-L point at X−2 would force a forbidden neighbor at X−1.
-/
namespace LangtonsAnt.Basin.Inlet
open Reed Gulf Grid Cone

structure Skirt (s : State) (q : Bool) (X y : Int) : Prop where
  shelf : Shelf s q X y
  close : ∀ ⦃t⦄, t<X → At s q t (y+3) → X-3≤t

variable {s : State} {w : Nat} {q : Bool} {L x a X y : Int}

theorem Wall.skirt (u : Wall s q X y) : Skirt s q X y :=
  ⟨u.shelf,fun _ ht hp => by have := u ht hp;omega⟩

theorem local_skirt (h : Cap s w) (hw : w≤11) (b : Sharp s w q x a X y)
    (hs : s.pos.1<X-2)
    (hl : ∀ ⦃t z⦄, At s q t z → z≤y+3 → X+y≤t+z) :
    Skirt s q X y := by
  refine ⟨?_,fun _ _ hp => by have := hl hp (by omega);omega⟩
  intro t z ht hp
  apply Int.le_of_not_gt
  intro hu
  have hz := hl hp (by omega)
  have west := b.first.west (h.relax hw)
  by_cases he : t=X-1
  · subst t;have := west _ hp;omega
  have hw' : ¬At s q (t-1) z := fun hh => by have := hl hh (by omega);omega
  have hv := Cape.flank (by omega : s.pos.1<t) hp hw'
  rw [show t+1=X-1 by omega] at hv
  have := west _ hv
  omega

theorem eventual_skirt (h : Cap s w) (hw : w≤11) (g : Gone s q) (f : Floor s q L) :
    ∃ B : Int, ∀ ⦃x a X y⦄, B≤x → Sharp s w q x a X y → X+y=L →
      Skirt s q X y := by
  obtain ⟨T,hT⟩ := f.1
  let A := s.pos.1+T
  obtain ⟨_,K,_,hK⟩ := western g A
  refine ⟨max (A+3) (A+L+3-K),?_⟩
  intro x a X y hx b he
  have := b.first.right
  apply local_skirt h hw b (by unfold A at *;omega)
  intro t z hp hz
  by_cases ht : t<A
  · have := hK ht hp;omega
  obtain ⟨i,hi,hr⟩ := at_rank hp
  have := prefix_bound s i
  have := hT i (by unfold A at ht;omega)
  omega

theorem bank (h : Cap s w) (hw : w≤11) (g : Gone s q) (f : Floor s q L)
    (d : Ledge s w q L) : Campaign s w q (fun _ X y => Skirt s q X y ∧ X+y=L) := by
  obtain ⟨B,hB⟩ := eventual_skirt h hw g f
  intro A k
  obtain ⟨x,a,X,y,hx,b,he⟩ := d (max A B) k
  exact ⟨x,a,X,y,by omega,b,hB (by omega) b he,he⟩

theorem fixed (h : Cap s w) (hw : w≤11) (hf : FiniteSupport s.board)
    (g : Gone s q) (f : Floor s q L) (d : Ledge s w q L) :
    ∃ r : (n : Nat) → Sample s w q n, ∀ n, Skirt s q (r n).X (r n).y ∧
      (r n).X+(r n).y=L ∧ (r n).x+(r n).a=L+14 := by
  have hh (n : Nat) := (bank h hw g f d).sample hf g n 0
  refine ⟨fun n => Classical.choose (hh n),?_⟩
  intro n
  have hu := Classical.choose_spec (hh n)
  have hb := (Classical.choose (hh n)).record.gap
  exact ⟨hu.1,hu.2,by dsimp only;have := hu.2;omega⟩

end LangtonsAnt.Basin.Inlet
