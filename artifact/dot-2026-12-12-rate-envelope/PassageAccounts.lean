import PassageShelf

/-!
# Depth charge with two independently adjustable parameters

Among cuts already attained, each pays either k+1 actual crossings, the
time quota of a shelf, or one remaining short slot. The latter two losses
have separate explicit upper bounds in terms of the deadline parameter C.
-/
namespace LangtonsAnt.FinitePassage
open Catalogue

/-- Partition all short attained cuts into expired budgets and occupied
slots, respecting the chosen depth k even when the catalogue is larger. -/
theorem short_accounts {s : State} {A : Int} {N i k C : Nat}
    (h₀ : s.pos.1 < A) (hw : ∀ p : Point, A ≤ p.1 → s.board p = false)
    (hd : DistinctThrough s A N) (hi : i≤N) (hc : k≤C)
    {xs : List Int} (hn : xs.Nodup)
    (hx : ∀ X ∈ xs, A ≤ X ∧ (∃ t ≤ i, X ≤ (run s t).pos.1) ∧
      (stack X s i).length ≤ k) :
    ∃ u v : Nat, C*C*u ≤ k*i ∧ v ≤ k*capacity C (k-1) ∧ xs.length=u+v := by
  obtain ⟨us,vs,nu,nv,hl,hu,hv⟩ := split_list xs (Expired s i C k) hn
  refine ⟨us.length,vs.length,?_,?_,hl⟩
  · apply expired_bound h₀ hw hd hi nu
    intro X h
    obtain ⟨hx',hh⟩ := hu X h
    exact ⟨(hx X hx').1,hh⟩
  · refine Nat.le_trans ?_ (fragment_length C k)
    refine slot_bound h₀ hw hd hi (fun _ h => fragment_ne_nil h) nv ?_
    intro X h
    obtain ⟨hx',hne⟩ := hv X h
    obtain ⟨ha,hr,hs⟩ := hx X hx'
    exact ⟨ha,short_fragment hc hne hs
      (reached_occupied (Int.lt_of_lt_of_le h₀ ha) hr)⟩

/-- No restriction on the chosen attained cuts except distinctness and
being in the initially white half-line. The endpoint correction to total
horizontal traffic uses the position at the observation time i. -/
theorem depth_accounts {s : State} {A : Int} {N i k C : Nat}
    (h₀ : s.pos.1 < A) (hw : ∀ p : Point, A ≤ p.1 → s.board p = false)
    (hd : DistinctThrough s A N) (hi : i≤N) (hc : k≤C)
    {xs : List Int} (hn : xs.Nodup)
    (hx : ∀ X ∈ xs, A ≤ X ∧ ∃ t ≤ i, X ≤ (run s t).pos.1) :
    ∃ u v : Nat, C*C*u ≤ k*i ∧ v ≤ k*capacity C (k-1) ∧
      4*(k+1)*xs.length ≤ i+1+2*reach s A i+4*(k+1)*(u+v) := by
  obtain ⟨ys,zs,ny,nz,hl,hy,hz⟩ := split_list xs
    (fun X => k+1 ≤ (stack X s i).length) hn
  have h1 := clipped_depth (s := s) (A := A) (N := i) (k := k+1) ny (by
    intro X h
    obtain ⟨hx',hs⟩ := hy X h
    exact ⟨(hx X hx').1,hs⟩)
  obtain ⟨u,v,hu,hv,hl'⟩ := short_accounts h₀ hw hd hi hc nz (by
    intro X h
    obtain ⟨hx',hs⟩ := hz X h
    obtain ⟨ha,hr⟩ := hx X hx'
    exact ⟨ha,hr,by omega⟩)
  refine ⟨u,v,hu,hv,?_⟩
  rw [hl,hl',Nat.mul_add]
  exact Nat.add_le_add_right h1 _

theorem reach_accounts {s : State} {A : Int} {N i k C : Nat}
    (h₀ : s.pos.1 < A) (hw : ∀ p : Point, A ≤ p.1 → s.board p = false)
    (hd : DistinctThrough s A N) (hi : i≤N) (hc : k≤C) :
    ∃ u v : Nat, C*C*u ≤ k*N ∧ v ≤ k*capacity C (k-1) ∧
      (4*k+2)*reach s A i ≤ N+1+4*(k+1)*(u+v) := by
  let xs := (List.range (reach s A i)).map fun j : Nat => A + j
  have hn : xs.Nodup :=
    List.nodup_iff_pairwise_ne.mpr ((List.nodup_iff_pairwise_ne.mp List.nodup_range).map
      (fun j : Nat => A+j) (fun _ _ h => by omega))
  have hx : ∀ X ∈ xs, A ≤ X ∧ ∃ t ≤ i, X ≤ (run s t).pos.1 := by
    intro X h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp hj
    unfold reach at this
    exact ⟨by omega,i,Nat.le_refl _,by omega⟩
  obtain ⟨u,v,hu,hv,hh⟩ := depth_accounts h₀ hw hd hi hc hn hx
  refine ⟨u,v,Nat.le_trans hu (Nat.mul_le_mul_left _ hi),hv,?_⟩
  simp only [xs,List.length_map,List.length_range] at hh
  rw [Nat.mul_succ,Nat.add_mul] at hh
  rw [Nat.add_mul,Nat.mul_succ 4 k]
  omega

end LangtonsAnt.FinitePassage

#print axioms LangtonsAnt.FinitePassage.short_accounts
#print axioms LangtonsAnt.FinitePassage.depth_accounts
#print axioms LangtonsAnt.FinitePassage.reach_accounts
