import BasinCoveAccount

/-!
# Eight query times per listed lower-rim contact

This runs on the full orbit. The temporal bound requires
every fenced query to be inside the proposed time interval.
No absence at either neighboring rank-r contact is needed.
-/
namespace LangtonsAnt.Basin.Cove
open Grid Gulf Pier Jetty Buoy Quay Marina Cone

variable {s : State} {q : Bool} {A B r X y a b : Int} {l : List Int} {L H : Nat}

theorem rate (w : Rim s q A B r) (u : Listed s q A B r l) :
    Credit (8*l.length) (Fence s q A B r) := by
  obtain ⟨v,⟨_,hv⟩,p⟩ := account w
  have sub : l ⊆ v := fun _ h => (hv _).mpr (u.2 _ h)
  have := u.1.length_le_of_subset sub
  exact cut p (by omega)

theorem span (w : Rim s q A B r) (u : Listed s q A B r l) (h : 0<l.length) :
    ∃ i j, Fence s q A B r i ∧ Fence s q A B r j ∧ i+8*l.length≤j+1 :=
  (rate w u).span (by omega)

theorem window (w : Rim s q A B r) (u : Listed s q A B r l)
    (within : ∀ i, Fence s q A B r i → L≤i ∧ i<H) :
    8*l.length≤H-L := by
  by_cases h : 0<l.length
  · obtain ⟨i,j,p,v,hq⟩ := span w u h
    have := within i p
    have := within j v
    omega
  omega

theorem western (w : Inlet.Wall s q X y) (hs : s.pos.1<A-1) (hc : Clear s (A-1))
    (hl : A≤B) (he : B<X) (u : Listed s q A B (X+y+2) l) :
    Credit (8*l.length) (Fence s q A B (X+y+2)) :=
  rate (Marina.western w hs hc hl he) u

theorem breach (w : Reed.Breach s q a b X y) (ht : Thin s 11)
    (hs : a≤A-2) (hl : A≤B) (he : B<X) (u : Listed s q A B (X+y+2) l) :
    Credit (8*l.length) (Fence s q A B (X+y+2)) :=
  rate (Marina.breach w ht hs hl he) u

end LangtonsAnt.Basin.Cove
