import PascalRoute

/-!
# Simultaneous axial displacements on hot paths

All four sign choices are available at the same threshold, although
the four paths need not be disjoint. A path's terminal displacement is
measured in the selected quadrant.
-/

namespace LangtonsAnt.RangePower.Pascal
open Patch (Guard)
open Root.Cone (flipY flipped)
noncomputable section

def orient (a b : Bool) (p : Point) : Point :=
  (if a then p.1 else -p.1,if b then p.2 else -p.2)

def arrive (a b : Bool) (p : Point) (x y : Nat) : Point :=
  (if a then p.1+x else p.1-x,if b then p.2+y else p.2-y)

def Walk (A : List Point) (p : Point) (a b : Bool) (x y : Nat) : Prop :=
  Trail (A.map (orient a b)) (orient a b p) x y

variable {A : List Point} {p : Point} {s : State} {n K h x y : Nat} {a b : Bool}

theorem Walk.arrival (w : Walk A p a b x y) : arrive a b p x y ∈ A := by
  obtain ⟨q,hq,he⟩ := List.mem_map.mp (Trail.mem w)
  have hq' : arrive a b p x y = q := by
    cases a <;> cases b <;> simp [spot,orient,arrive,Prod.ext_iff] at he ⊢ <;> omega
  rwa [hq']

theorem signed (g : Guard s n A K) (p : Point) (a b : Bool) :
    ∃ u, Guard u n (A.map (orient a b)) K ∧ visits u n (orient a b p) = visits s n p := by
  cases b
  · obtain ⟨t,ht,hv⟩ := flipped g p
    cases a
    · refine ⟨mirror t,?_,(mirror_visits t n (flipY p)).trans hv⟩
      have he := ht.reflect
      rw [List.map_map] at he
      exact he
    · exact ⟨t,ht,hv⟩
  · cases a
    · exact ⟨mirror s,g.reflect,mirror_visits s n p⟩
    · refine ⟨s,?_,rfl⟩
      change Guard s n (A.map id) K
      rwa [List.map_id]

theorem four (g : Guard s n A K) (hp : p∈A) (a b : Bool)
    (hh : (2*K+1)*2^h+2<2*visits s n p) :
    ∃ d e, Walk A p a b d e ∧ h^2<25*((d+1)*(e+1)) := by
  obtain ⟨t,ht,hv⟩ := signed g p a b
  rw [←hv] at hh
  obtain ⟨d,e,hw,he⟩ := route ht (List.mem_map.mpr ⟨_,hp,rfl⟩) hh
  obtain ⟨r,hr,hz⟩ := entropy (d+1) (e+1) (by omega) (by omega)
  have hs : h<r := by
    apply Nat.lt_of_not_ge
    intro ha
    rw [Nat.mul_comm] at he
    exact Nat.not_lt_of_ge (Nat.mul_le_mul_right _
      (Nat.le_trans hr (Nat.pow_le_pow_right (by decide) ha))) he
  exact ⟨d,e,hw,Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left hs (by decide)) hz⟩

def hot (s : State) (n K : Nat) := (sites s n).filter (fun p => K < visits s n p)

theorem mem_hot : p∈hot s n K ↔ K < visits s n p := by
  simp only [hot,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun h => h.2,fun h => ⟨mem_sites (by omega : 0<visits s n p),h⟩⟩

theorem guard_hot (s : State) (n K : Nat) : Guard s n (hot s n K) K := by
  intro p h
  exact Nat.le_of_not_gt (fun he => h.1 (mem_hot.mpr he))

theorem force (a b : Bool) (hh : (2*K+1)*2^h+2<2*visits s n p) :
    ∃ d e, Walk (hot s n K) p a b d e ∧ K < visits s n (arrive a b p d e) ∧
      h^2<25*((d+1)*(e+1)) := by
  have ht := Nat.le_mul_of_pos_right (2*K+1) (Nat.pow_pos (n:=h) (by decide : 0<2))
  obtain ⟨d,e,w,hw⟩ := four (guard_hot s n K) (mem_hot.mpr (by omega)) a b hh
  exact ⟨d,e,w,mem_hot.mp w.arrival,hw⟩

end
end LangtonsAnt.RangePower.Pascal
