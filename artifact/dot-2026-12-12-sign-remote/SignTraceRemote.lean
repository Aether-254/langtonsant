import SignCrossTemporal

/-!
# Persistent labels of the two record links

The phase endpoints and their two sites are fixed across a chosen
block. All four phase labels and both sites may change when asking
for a different block. The stable-horizon hypothesis is needed only
for the period-P and persistent-phase conclusions.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket.Crossing
open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active Bilateral.Active.Focus
open Onset.Cost

variable {s : State} {i j k l n a b T U V P M R L : Nat} {x y : Point}

def Labelled (s : State) (P T R L : Nat) :=
  ∃ i j k l n, T≤i ∧ Block s i j k l n R L ∧
    ∀ a, a≤L → Link s P T R (n+a) i j ∧ Link s P T R (n+a) k l

theorem downgrade (h : Block s i j k l n (max R M) L) : Block s i j k l n R L := by
  refine ⟨h.toAdjacent,h.left,h.reserve,h.right,?_⟩
  intro a ha
  obtain ⟨hx,hy⟩ := h.remote a ha
  unfold Near at hx hy ⊢
  omega

theorem labelled (hs : Supply s) (hm : ¬Moves s) (hc : Core s P U M)
    (T R L : Nat) : Labelled s P T R L := by
  obtain ⟨B,hb⟩ := label hs hc T R
  obtain ⟨i,j,k,l,n,hi,hh⟩ := cofinal hs hm (max T B) (max R M) L
  refine ⟨_,_,_,_,_,by omega,downgrade hh,?_⟩
  intro a ha
  have hk := hh.order
  have hn := hh.left
  obtain ⟨hx,hy⟩ := hh.remote a ha
  obtain ⟨hg,hq⟩ := hh.pair ha
  exact ⟨hb _ _ _ (by omega) hg hx,hb _ _ _ (by omega) hq hy⟩

theorem labelled_thick (h : ∀ T R L, Labelled s P T R L) : Thick s := by
  intro T R L
  obtain ⟨i,j,k,l,n,hi,hh,_⟩ := h T R L
  have hk := hh.order
  have hn := hh.left
  exact ⟨_,_,_,by omega,hh.sites,fun _ ha => hh.remote_pair ha⟩

theorem periodic (h : Stable s P) (hp : 0<P) :
    Frequent s ↔ Supply s ∧ ∃ U v, HighwayFrom s U P v := by
  rw [arbitrary]
  exact and_congr_right fun hs => shifted_iff hs h hp

theorem phased (hs : Supply s) (h : Stable s P) (hp : 0<P) :
    (¬∃ U v, HighwayFrom s U P v) ↔ ∀ T R L, Labelled s P T R L := by
  rw [←shifted_iff hs h hp]
  constructor
  · intro hm
    obtain ⟨U,M,hc⟩ := core h hp
    exact labelled hs hm hc
  exact fun he => (obstruction hs).mpr (labelled_thick he)

theorem roles (h : Link s P T R n i j) (g : Link s P T R n k l) :
    Sink s P (i%P) ∧ Source s P (j%P) ∧ Sink s P (k%P) ∧ Source s P (l%P) :=
  ⟨h.terminal,h.initial,g.terminal,g.initial⟩

theorem terminals (h : Sink s P i) (g : Sink s P k) : Linked s P i k ↔ i=k := by
  rw [Linked,or_iff_left (g i),or_iff_left (h k)]

theorem initials (h : Source s P j) (g : Source s P l) : Linked s P j l ↔ j=l := by
  rw [Linked,or_iff_left (h l),or_iff_left (g j)]

theorem mixed (h : Sink s P i) (g : Source s P l) (he : i=l) :
    ∀ r, Linked s P i r ↔ i=r := by
  subst l
  intro r
  rw [Linked,or_iff_left (g r),or_iff_left (h r)]

end LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket.Crossing
