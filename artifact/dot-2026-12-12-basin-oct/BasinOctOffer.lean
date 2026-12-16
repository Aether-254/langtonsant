import BasinOctGreedy
import BasinOctSound
import BasinTierHierarchy
import BasinSprayDiscoveries

/-!
# Transferring full-block payments across first arrivals

An offer can be a physical count or the available class count at
a cyclic residue. Clean replays count only queries before the chosen
first arrival. An initially black query contributes at the actual
width where it was used. In particular a clean nine-column replay
from the six-height case can pay an entire block, saving one more
twelve-column credit.
-/
namespace LangtonsAnt.Basin.Oct
open Tier Spray Oblique.Clock

def sightings (s : State) (N : Nat) := Survey.arrivals s (fun _ => true) N

def booked (f : Int → Nat) (g : Int → Nat → Nat) (x : Int) :=
  f x+g x 1+2*g x 3+2*g x 9+g x 12

def Offers (s : State) (N : Nat) (X : Int) (f : Int → Nat) (g : Int → Nat → Nat) :=
  ∀ x, X≤x → Offer s N x (f x) (g x)

variable {s : State} {N i w d : Nat} {X : Int}
  {f : Int → Nat} {g : Int → Nat → Nat}

theorem physical (s : State) (N : Nat) (x : Int) : Group s N x (bill (sightings s N) x) := by
  let row := (sightings s N).filter fun p => decide (p.1=x)
  have hn : row.Nodup := (Survey.unique _ _ _).filter _
  refine ⟨row.map Prod.snd,?_,List.length_map _,?_⟩
  · apply List.pairwise_map.mpr
    apply hn.imp_of_mem
    intro a b ha hb hn he
    have ha' := of_decide_eq_true (List.mem_filter.mp ha).2
    have hb' := of_decide_eq_true (List.mem_filter.mp hb).2
    exact hn (Prod.ext (ha'.trans hb'.symm) he)
  · intro y hy
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
    obtain ⟨hh,hx⟩ := List.mem_filter.mp hp
    obtain ⟨j,hj,he⟩ := (Survey.arrivals_iff.mp hh).1
    exact ⟨j,hj,he.trans (Prod.ext (of_decide_eq_true hx) rfl)⟩

theorem clean_cover (hh : First s (X+w) i) (hc : ¬Spot s i X w) (hi : i≤N) :
    Covers (Erased s X) i (sightings s N) := by
  intro k hk
  rw [←local_replay hh hc k (by omega)]
  exact all_points s N k (by omega)

theorem Offers.covers (h : Offers s N X f g) :
    ∀ x, X≤x → bill (sightings s N) x≤f x :=
  fun x hx => (h x hx).heights (physical s N x)

theorem Offers.early (h : Offers s N X f g) (tab : Closed 6)
    (hs : s.pos.1<X) (he : X+9≤(run s N).pos.1) :
    7≤f X+g X 1+2*g X 3+2*g X 9 ∨ Pays f X := by
  rcases pass_or_spot (w:=9) hs (by omega : X+(9:Nat)≤(run s N).pos.1) with ht|ht
  · obtain ⟨r,hr,hh,hc⟩ := ht
    have hx : X+9≤(run (Erased s X) r).pos.1 := by
      rw [←local_replay hh hc _ (Nat.le_refl _),hh.1];omega
    rcases tab.early (s:=Erased s X) hs (clean s X) hx (clean_cover hh hc hr) with hz|hz
    · have := h.covers X (Int.le_refl _)
      exact Or.inl (by omega)
    · exact Or.inr (hz.lift h.covers)
  · have ho := h X (Int.le_refl _)
    have := ho.black _ ht
    have := ho.three hs (by omega)
    exact Or.inl (by omega)

theorem singleton (h : 8≤f X) : Pays f X := by
  refine ⟨1,by decide,by decide,?_⟩
  simpa [cash] using h

theorem Offers.deep (h : Offers s N X f g) (tab : Checked)
    (hs : s.pos.1<X) (he : X+12≤(run s N).pos.1) : Pays (booked f g) X := by
  have hu (x) (_ : X≤x) : f x≤booked f g x := by unfold booked;omega
  rcases pass_or_spot (w:=12) hs (by omega : X+(12:Nat)≤(run s N).pos.1) with ht|ht
  · obtain ⟨r,hr,hh,hc⟩ := ht
    have hx : X+12≤(run (Erased s X) r).pos.1 := by
      rw [←local_replay hh hc _ (Nat.le_refl _),hh.1];omega
    have hh' := tab.local_block (s:=Erased s X) hs (clean s X) hx (clean_cover hh hc hr)
    exact (hh'.lift h.covers).up hu
  · rcases h.early tab.six hs (by omega) with hz|hz
    · have := (h X (Int.le_refl _)).black _ ht
      apply singleton
      unfold booked
      omega
    · exact hz.up hu

theorem Offers.next (h : Offers s N X f g) (tab : Checked)
    (hs : s.pos.1<X) (he : X+(d:Int)=(run s N).pos.1) (hd : 0<d) :
    fee d≤booked f g X ∨ 8≤d ∧ Pays (booked f g) X := by
  by_cases h12 : 12≤d
  · exact Or.inr ⟨by omega,h.deep tab hs (by omega)⟩
  by_cases h9 : 9≤d
  · rcases h.early tab.six hs (by omega) with hz|hz
    · exact Or.inl (by unfold fee booked;rw [ite_eq_right h12,ite_eq_left h9];omega)
    · exact Or.inr ⟨by omega,hz.up (fun _ _ => by unfold booked;omega)⟩
  have ho := h X (Int.le_refl _)
  left
  unfold fee booked
  rw [ite_eq_right h12,ite_eq_right h9]
  split
  · have := ho.three hs (by omega);omega
  · have := ho.one hs (by omega);omega

end LangtonsAnt.Basin.Oct
