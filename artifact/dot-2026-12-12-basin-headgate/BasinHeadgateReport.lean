import BasinHeadgateFourth

/-!
# Five occupied columns require at least 46 four-band query times

A seventeenth peak query already costs more. Otherwise two
independent internal hubs force a fourth free odd query, counted
in addition to every successor of the participating even queries.
The estimate is local and requires no periodicity.
-/
namespace LangtonsAnt.Basin.Headgate
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Cove
open Weir Levee Sluice

variable {s : State} {q : Bool} {r x y z w : Int} {m n d u i j k t : Nat}

theorem fourth (a : Line s q x r 5) (u : ¬Row s q (x+1) (r+2) 5 17) :
    Credit 4 (Bonus s q x r 5) := by
  cases q
  · exact right a u
  exact left a u

theorem bounty (a : Line s q x r m) (p : Row s q (x+1) (r+2) m n)
    (g : Credit d (Bonus s q x r m)) :
    Credit (m+n+(m+n+d)) (Fence s q x (x+m) r) := by
  have h := a.even p
  have pay : Credit (m+n) (fun i => ∃ j, EvenLayer s q x r m j ∧ j+1=i) := by
    obtain ⟨v,nd,l,w⟩ := h
    refine ⟨v.map Nat.succ,List.Pairwise.map Nat.succ (fun _ _ h e => h (Nat.succ.inj e)) nd,
      by simp [l],?_⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact ⟨j,w _ hj,rfl⟩
  have odd : Credit (m+n+d) (fun i => OddLayer s q x r m i ∧ Fence s q x (x+m) r i) := by
    apply Credit.join pay g
    · rintro i ⟨j,hj,rfl⟩
      exact neighbor a.chain hj (Jetty.next _ _ _)
    · exact fun i b => ⟨b.1,b.2.1⟩
    rintro i ⟨j,hj,rfl⟩ b
    exact b.2.2 j hj rfl
  apply Credit.join h odd
  · intro i e;unfold EvenLayer at e;unfold Fence;omega
  · exact fun _ v => v.2
  intro i u v
  have z := v.1
  unfold EvenLayer at u
  unfold OddLayer at z
  omega

theorem price (a : Line s q x r 5) : Credit 46 (Fence s q x (x+5) r) := by
  by_cases h : Row s q (x+1) (r+2) 5 17
  · exact Cove.cut (Sluice.halo a (by decide) h) (by decide)
  have u : Row s q (x+1) (r+2) 5 16 := Dike.high (line a) (by decide)
  exact bounty a u (fourth a h)

end LangtonsAnt.Basin.Headgate
