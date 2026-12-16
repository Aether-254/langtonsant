import SignCrossEscape

/-!
# Fixed distinct sites over an entire block

One pair of consecutive record links suffices for the whole block.
The same endpoints therefore give the two sites at each cut. The
sites are not asserted to be far from one another.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket.Crossing
open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active Bilateral.Active.Focus
open Onset.Cost

variable {s : State} {i j k l n a b T U V P M R L : Nat} {x y : Point}

structure Block (s : State) (i j k l n R L : Nat) : Prop extends Adjacent s i j k l where
  left : k<n
  reserve : n+L≤j
  right : j<l
  remote : ∀ a, a≤L →
    ¬Near (run s (n+a)).pos (run s i).pos R ∧ ¬Near (run s (n+a)).pos (run s k).pos R

theorem Block.sites (h : Block s i j k l n R L) :
    (run s i).pos≠(run s k).pos := by
  have hm := h.left
  have hn := h.reserve
  exact separate h.toAdjacent (by omega)

theorem Block.pair (h : Block s i j k l n R L) (ha : a≤L) :
    Span s (n+a) i j ∧ Span s (n+a) k l := by
  have hi := h.order
  have hk := h.left
  have hj := h.reserve
  have hl := h.right
  exact ⟨span_iff.mpr ⟨h.first.toNext,by omega,by omega,h.first.white⟩,
    span_iff.mpr ⟨h.second.toNext,by omega,by omega,h.second.white⟩⟩

theorem Block.margins (h : Block s i j k l n R L) :
    k+2*R<n ∧ n+L+2*R<j ∧ i+4*(R+1)≤j ∧ k+4*(R+1)≤l := by
  have h₀ := (h.pair (Nat.zero_le L)).2.margins (h.remote _ (Nat.zero_le L)).2
  have h₁ := (h.pair (Nat.le_refl L)).1.margins (h.remote _ (Nat.le_refl L)).1
  omega

theorem fit (hs : Supply s) (h : Adjacent s i j k l)
    (hg : k+(price R L+L)<j) :
    ∃ n, n≤k+1+price R L ∧ Block s i j k l n R L := by
  obtain ⟨n,hl,hu,hf⟩ := outside_two s (run s i).pos (run s k).pos (k+1) R L
  exact ⟨n,hu,h,hl,by omega,h.ends hs,hf⟩

theorem late (hs : Supply s) (hm : ¬Moves s) (R L : Nat) :
    ∃ V, ∀ i j, V≤i → Record s i j → ∃ k l n, Block s i j k l n R L := by
  obtain ⟨V,hv⟩ := successor hs hm (price R L+L)
  refine ⟨V,?_⟩
  intro i j hi hh
  obtain ⟨k,l,ha,hg⟩ := hv i j hi hh
  obtain ⟨n,_,hn⟩ := fit hs ha hg
  exact ⟨_,_,_,hn⟩

theorem cofinal (hs : Supply s) (hm : ¬Moves s) (T R L : Nat) :
    ∃ i j k l n, T≤i ∧ Block s i j k l n R L := by
  obtain ⟨V,hv⟩ := late hs hm R L
  obtain ⟨i,j,hi,_,hh⟩ := (records hs).mp hm (max T V)
  obtain ⟨k,l,n,hb⟩ := hv i j (by omega) hh
  exact ⟨_,_,_,_,_,by omega,hb⟩

end LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket.Crossing
