import BasinMarinaSplit

/-!
# Accounting without assumptions on the outside low contacts

The lower rim, initial white margin and start side remain explicit.
Contacts at the two same-rank endpoints need not be absent. The
measure is a count of query times, not distinct points.
-/
namespace LangtonsAnt.Basin.Marina
open Grid Gulf Pier Jetty Buoy Quay Cone

variable {s : State} {q : Bool} {A B X y r a b : Int} {l : List Int} {L H : Nat}

theorem Rim.rate (w : Rim s q A B r) (u : Listed s q A B r l) :
    Credit ((15*l.length+1)/2) (Fence s q A B r) := by
  obtain ⟨v,n,⟨_,hv⟩,hn,ts,ht,he,hp⟩ := w.bill
  have sub : l ⊆ v := fun _ h => (hv _).mpr (u.2 _ h)
  have := u.1.length_le_of_subset sub
  exact ⟨_,ht.sublist (List.take_sublist ((15*l.length+1)/2) ts),
    List.length_take_of_le (by omega),fun i h => hp i (List.mem_of_mem_take h)⟩

theorem Rim.span (w : Rim s q A B r) (u : Listed s q A B r l) (h : 0<l.length) :
    ∃ i j, Fence s q A B r i ∧ Fence s q A B r j ∧ 2*i+15*l.length≤2*j+2 := by
  obtain ⟨i,j,p,v,hq⟩ := (w.rate u).span (by omega)
  exact ⟨i,j,p,v,by omega⟩

theorem Rim.window (w : Rim s q A B r) (u : Listed s q A B r l)
    (cut : ∀ i, Fence s q A B r i → L≤i ∧ i<H) :
    15*l.length≤2*(H-L) := by
  by_cases h : 0<l.length
  · obtain ⟨i,j,p,v,hq⟩ := w.span u h
    have := cut i p
    have := cut j v
    omega
  omega

theorem western (w : Inlet.Wall s q X y) (hs : s.pos.1<A-1) (hc : Clear s (A-1))
    (hl : A≤B) (he : B<X) : Rim s q A B (X+y+2) := by
  refine ⟨hs,hc,hl,?_⟩
  intro t _ ht p
  have := w (by omega) p
  omega

theorem breach (w : Reed.Breach s q a b X y) (ht : Thin s 11)
    (hs : a≤A-2) (hl : A≤B) (he : B<X) : Rim s q A B (X+y+2) := by
  have := w.side
  refine ⟨by omega,fun p hp => w.blank p (by omega),hl,?_⟩
  intro t l h p
  have := w.charge ht (by omega) (by omega) p
  omega

end LangtonsAnt.Basin.Marina
