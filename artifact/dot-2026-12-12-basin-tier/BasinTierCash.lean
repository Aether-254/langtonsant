import BasinTierHierarchy
import BasinSprayTokens

/-!
# Separate credits at the three radii

The same dark site issues a single coupon at each possible start of
the width-one slab, two for each width-three start, and either one
or two for each width-nine start. Thus a single dark point has a
fixed total cost independent of the distance travelled.
-/
namespace LangtonsAnt.Basin.Tier
open Spray

def stamps (D : List Point) (w : Nat) :=
  D.flatMap fun p => (List.range w).map fun j : Nat => (p.1-(j:Int),p.2)

def fund (L D : List Point) (R : Nat) :=
  L ++ stamps D 1 ++ copies (stamps D 3) 2 ++ copies (stamps D 9) R

variable {s : State} {L D : List Point} {N w : Nat} {X : Int}

theorem stamp_size (D : List Point) (w : Nat) : (stamps D w).length=w*D.length := by
  induction D with
  | nil => rfl
  | cons p D ih =>
    unfold stamps at *
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,
      List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem fund_size (L D : List Point) (R : Nat) :
    (fund L D R).length=L.length+(7+R*9)*D.length := by
  rw [fund,List.length_append,List.length_append,List.length_append,
    copies_size,copies_size,stamp_size,stamp_size,stamp_size,Nat.add_mul,
    Nat.mul_assoc R]
  omega

theorem fund_bill (L D : List Point) (R : Nat) (X : Int) :
    bill (fund L D R) X=bill L X+bill (stamps D 1) X+
      2*bill (stamps D 3) X+R*bill (stamps D 9) X := by
  rw [fund,bill_append,bill_append,bill_append,copies_bill,copies_bill]

theorem stamp (hD : Drawn s N D) (ht : Spot s N X w) : 1≤bill (stamps D w) X := by
  obtain ⟨i,hi,hl,hu,hb⟩ := ht
  let p := (run s i).pos
  have hp : p∈D := hD i hi hb
  have hj : (p.1-X).toNat<w := by dsimp [p];omega
  apply at_least (L:=stamps D w) X [p.2] (by simp)
  intro y hy
  obtain rfl : y=p.2 := by simpa using hy
  exact List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr
    ⟨_,List.mem_range.mpr hj,Prod.ext (by dsimp [p];omega) rfl⟩⟩

theorem offer (hL : Covers s N L) (hD : Drawn s N D) (X : Int) :
    Offer s N X (bill L X) (fun w => bill (stamps D w) X) :=
  ⟨fun h => h.charge hL (Nat.le_refl _),fun _ => stamp hD⟩

theorem base (hL : Covers s N L) (D : List Point)
    (R : Nat) (hs : s.pos.1<(run s N).pos.1) :
    1≤bill (fund L D R) s.pos.1 := by
  have hn : 0<N := by
    by_cases h : N=0
    · rw [h,run_zero] at hs;omega
    · omega
  have h0 : s.pos ∈ L := hL 0 hn
  have h1 : 1≤bill L s.pos.1 := by
    apply at_least _ [s.pos.2] (by simp)
    intro y hy
    rw [List.mem_singleton.mp hy]
    exact h0
  rw [fund_bill]
  omega

theorem pay (hL : Covers s N L) (hD : Drawn s N D) (R : Nat)
    (hs : s.pos.1<X) :
    (X+1≤(run s N).pos.1 → 3≤bill (fund L D R) X) ∧
    (X+3≤(run s N).pos.1 → 5≤bill (fund L D R) X) := by
  rw [fund_bill]
  have h := offer hL hD X
  constructor
  · intro he;have := h.one hs he;omega
  · intro he;have := h.three hs he;omega

theorem full (hL : Covers s N L) (hD : Drawn s N D) (hs : s.pos.1<X)
    (he : X+9≤(run s N).pos.1) : 6≤bill (fund L D 1) X := by
  rw [fund_bill,Nat.one_mul]
  exact (offer hL hD X).nine hs he

end LangtonsAnt.Basin.Tier
