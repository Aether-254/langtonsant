import BasinDeltaCuts

/-!
# Selected low phases have distinct physical columns

The injection uses the two forbidden neighbors of an exposed
vertex. Zero initial time is ruled out by the west margin.
-/
namespace LangtonsAnt.Basin.Delta
open Grid Gulf Pier Jetty Buoy Quay Marina

variable {s : State} {q : Bool} {r d X A B : Int} {P k n i b : Nat}

def contacts (s : State) (q : Bool) (P b n : Nat) (r : Int) : List Int :=
  (phases s q (n*P) r 0).map fun i => (run s (b*P+i)).pos.1

theorem March.card (h : March s q P k) (b n : Nat) (r : Int) :
    (contacts s q P b n r).length = n * (phases s q P r 0).length := by
  rw [contacts,List.length_map,h.copies]

theorem touch (hi : rank s q i=r) {x : Int} (hx : (run s i).pos.1=x) :
    (run s i).pos=(x,sign q (r-x)) := by
  unfold rank height at hi
  have he : r-x = sign q (run s i).pos.2 := by omega
  rw [he,sign_twice,←hx]

theorem missing (m : ∀ i, r≤rank s q i) {x y : Int} (u : x+y<r) :
    ¬At s q x y := by
  intro a
  obtain ⟨i,_,p⟩ := at_rank a
  have := m i
  omega

theorem unique (m : ∀ i, r≤rank s q i) {x : Int} (hs : s.pos.1<x) :
    Cape.Once s q x (r-x) := by
  apply Cape.low_once _ (missing m (by omega)) (missing m (by omega))
  intro e
  rw [e] at hs
  dsimp only at hs
  omega

theorem March.selected (h : March s q P k) (m : ∀ i, r≤rank s q i)
    (hs : s.pos.1 < west s P k b-1) (n : Nat) :
    Listed s q (west s P k b) (east s P k b n) r (contacts s q P b n r) := by
  constructor
  · unfold contacts List.Nodup
    rw [List.pairwise_map]
    have hn : (phases s q (n*P) r 0).Nodup := List.nodup_range.sublist (List.filter_sublist)
    refine List.Pairwise.imp_of_mem ?_ hn
    intro a c ha hc ne eq
    obtain ⟨ia,ra⟩ := low.mp ha
    obtain ⟨_,rc⟩ := low.mp hc
    have hx := (h.fit b ia).1
    have u := unique m (show s.pos.1<(run s (b*P+a)).pos.1 from by omega)
    have w := u _ _ (touch ((h.shift b a).2.trans ra) rfl)
      (touch ((h.shift b c).2.trans rc) eq.symm)
    exact ne (Nat.add_left_cancel w)
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨a,c⟩ := low.mp hi
    exact ⟨(h.fit b a).1,(h.fit b a).2,b*P+i,touch ((h.shift b i).2.trans c) rfl⟩

theorem March.slab (h : March s q P k) (m : ∀ i, r≤rank s q i)
    (hc : Clear s X) (hs : s.pos.1 < west s P k b-1)
    (hx : X≤west s P k b-1) (n : Nat) :
    Dam.count (n*k+2*P+1) (n*(phases s q P r 0).length) ≤
      (b+n+2*P+3)*(phases s q P r 3).length := by
  have w : Rim s q (west s P k b) (east s P k b n) r :=
    ⟨hs,fun p hp => hc p (Int.le_trans hx hp),(width s P k b n).2,
      fun _ _ _ => missing m (by omega)⟩
  have a := h.fence (Dam.rate w (h.selected m hs n))
  rw [(width s P k b n).1,h.card] at a
  exact a

end LangtonsAnt.Basin.Delta
