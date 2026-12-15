import BasinWingLedger

/-!
# Only the projection of initially black sites matters

The list D records columns, not individual black points. It is enough
to know that each initially black query has some representative with
the same first coordinate. The representative's height is unused.
-/
namespace LangtonsAnt.Basin.Wing
open Tier Spray

def Shade (s : State) (N : Nat) (D : List Point) :=
  ∀ i, i<N → s.board (run s i).pos=true → ∃ p∈D, p.1=(run s i).pos.1

variable {s : State} {N w : Nat} {X : Int} {L D : List Point}

theorem shade (h : Drawn s N D) : Shade s N D :=
  fun i hi hb => ⟨_,h i hi hb,rfl⟩

theorem Shade.stamp (hD : Shade s N D) (ht : Spot s N X w) :
    1≤bill (stamps D w) X := by
  obtain ⟨i,hi,hl,hu,hb⟩ := ht
  obtain ⟨p,hp,he⟩ := hD i hi hb
  have hj : (p.1-X).toNat<w := by omega
  apply at_least (L:=stamps D w) X [p.2] (by simp)
  intro y hy
  obtain rfl : y=p.2 := by simpa using hy
  exact List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr
    ⟨_,List.mem_range.mpr hj,Prod.ext (by omega) rfl⟩⟩

theorem Shade.offer (hD : Shade s N D) (hL : Covers s N L) (X : Int) :
    Offer s N X (bill L X) (fun w => bill (stamps D w) X) :=
  ⟨fun h => h.charge hL (Nat.le_refl _),fun _ => hD.stamp⟩

theorem Shade.pay (hD : Shade s N D) (hL : Covers s N L) (R : Nat)
    (hs : s.pos.1<X) :
    (X+1≤(run s N).pos.1 → 3≤bill (fund L D R) X) ∧
    (X+3≤(run s N).pos.1 → 5≤bill (fund L D R) X) := by
  rw [fund_bill]
  have h := hD.offer hL X
  constructor
  · intro he;have := h.one hs he;omega
  · intro he;have := h.three hs he;omega

theorem Shade.full (hD : Shade s N D) (hL : Covers s N L) (hs : s.pos.1<X)
    (he : X+9≤(run s N).pos.1) : 6≤bill (fund L D 1) X := by
  rw [fund_bill,Nat.one_mul]
  exact (hD.offer hL X).nine hs he

end LangtonsAnt.Basin.Wing
