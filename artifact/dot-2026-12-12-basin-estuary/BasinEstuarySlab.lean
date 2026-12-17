import BasinEstuaryInterior

/-!
# Padded sample and seam loss

After padding by D=2(2P+1) copies, the finite selected-start list
has at most nR+DA entries. No hypothesis is imposed on contacts
outside the sample, including unselected visits in the same slab.
-/
namespace LangtonsAnt.Basin.Estuary
open Grid Gulf Pier Jetty Buoy Quay Marina Delta

variable {s : State} {q : Bool} {r x y X : Int} {P k n i j b : Nat} {l : List Int}

theorem disjoint (h : March s q P k) (m : ∀ i, r≤rank s q i)
    (hs : s.pos.1<west s P k b-1) (p : l.Nodup)
    (e : ∀ t, t∈l ↔
      t∈contacts s q P b (n+(margin P+margin P)) r ∧
      t-1∉contacts s q P b (n+(margin P+margin P)) r) :
    l.length + n*(ties k (columns s q P k r)).length ≤
      (n+(margin P+margin P))*(columns s q P k r).length := by
  have hs' : s.pos.1<west s P k (b+margin P)-1 := by
    unfold west at hs ⊢
    rw [Nat.add_mul]
    omega
  have nd : (interior s q P k b n r).Nodup :=
    (h.selected m hs' n).1.sublist List.filter_sublist
  have u : (l ++ interior s q P k b n r).Nodup := by
    refine List.nodup_append.mpr ⟨p,nd,?_⟩
    rintro x hx y hy rfl
    exact ((e x).mp hx).2 (realizes h hy).2
  have v : l ++ interior s q P k b n r ⊆ contacts s q P b (n+(margin P+margin P)) r := by
    intro x hx
    rcases List.mem_append.mp hx with a|a
    · exact ((e x).mp a).1
    exact (realizes h a).1
  have ql := u.length_le_of_subset v
  rw [List.length_append,interior_card h,h.card] at ql
  rw [columns,List.length_map]
  exact ql

theorem bound {d p a u r n : Nat}
    (h : d+n*u≤(n+p)*a) (e : r+u=a) : d≤n*r+p*a := by
  rw [Nat.add_mul,←e,Nat.mul_add n] at h
  rw [←e]
  omega

theorem finite (h : March s q P k) (m : ∀ i, r≤rank s q i)
    (hc : Clear s X) (hs : s.pos.1<west s P k b-1)
    (hx : X≤west s P k b-1) (n : Nat) :
    28*(n*(columns s q P k r).length) +
      20*((margin P+margin P)*(columns s q P k r).length) ≤
    3*((b+(n+(margin P+margin P))+2*P+3)*(phases s q P r 3).length) +
      8*(n*(starts k (columns s q P k r)).length) := by
  let u := n+(margin P+margin P)
  have w : Rim s q (west s P k b) (Delta.east s P k b u) r :=
    ⟨hs,fun p hp => hc p (Int.le_trans hx hp),(width s P k b u).2,
      fun _ _ _ => missing m (by omega)⟩
  obtain ⟨d,_,nd,p,_,_,_,v,_,c⟩ := Dam.starts w (h.selected m hs u)
  have t := h.fence c
  have lim := bound (disjoint h m hs nd p) (lengths k (columns s q P k r))
  have card : (contacts s q P b u r).length = u*(columns s q P k r).length := by
    rw [h.card,columns,List.length_map]
  rw [card] at v
  unfold u at v t
  rw [Nat.add_mul] at v
  omega

theorem cyclic (h : March s q P k) (hc : Clear s X)
    (e : ∀ i, i<P → r≤rank s q i) :
    28*(columns s q P k r).length ≤
      3*(phases s q P r 3).length + 8*(starts k (columns s q P k r)).length := by
  obtain ⟨b,hs,hx⟩ := Delta.offset s X P h.speed
  apply uniform (c:=3*((b+(margin P+margin P)+2*P+3)*(phases s q P r 3).length))
  intro n
  have z := finite h (h.floor e) hc hs hx n
  rw [show b+(n+(margin P+margin P))+2*P+3=n+(b+(margin P+margin P)+2*P+3) by omega,
    Nat.add_mul n] at z
  rw [Nat.mul_add,Nat.mul_left_comm n 28,Nat.mul_left_comm n 3,Nat.mul_left_comm n 8]
  omega

end LangtonsAnt.Basin.Estuary
