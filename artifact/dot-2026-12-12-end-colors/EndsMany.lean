import EndsTime
import EndsPack

/-!
# Spatially independent obstructions to sparse wall traffic
-/

namespace LangtonsAnt.Picket.Mesh
open Mouth.Pocket.Ten (rangeSize)

noncomputable section

variable {s : State} {D : Int → Prop} {m n K : Nat}

def DistinctEnds (u v : Point × Point) : Prop :=
  u.1≠v.1 ∧ u.1≠v.2 ∧ u.2≠v.1 ∧ u.2≠v.2

private def pairs (u : Point × Point) := [u.1,u.2]

private theorem pair_len (L : List (Point × Point)) :
    (L.flatMap pairs).length=2*L.length := by
  have hh : ∀ u, (pairs u).length=2 := fun _ => rfl
  simp only [List.length_flatMap,hh,List.map_const',List.sum_replicate_nat,Nat.mul_comm L.length]

/-- The endpoints of any two selected contacts are disjoint. The same
site can be used at both ends of an individual contact. -/
theorem independent (h : Spaced D (5+2*m)) (hm : m≤3)
    (hv : visits Prod.fst D s n≤K ∨ visits Prod.snd D s n≤K) (J : Nat)
    (hn : deadline m K (2*(J-1)+1)≤n) (b c : Bool) :
    ∃ L : List (Point × Point), L.length=J ∧ L.Pairwise DistinctEnds ∧
      ∀ u, u∈L → Contact s n b c u.1 u.2 := by
  induction J with
  | zero => exact ⟨[],rfl,.nil,by simp⟩
  | succ J ih =>
    have ht := Nat.le_trans (deadline_mono (Nat.le_refl K)
      (show 2*(J-1)+1≤2*(J+1-1)+1 by omega)) hn
    obtain ⟨L,hl,hd,hc⟩ := ih ht
    obtain ⟨p,q,hpq,hp,hq⟩ := survives h hm hv hn (L.flatMap pairs)
      (by rw [pair_len,hl];omega) b c
    refine ⟨(p,q)::L,by rw [List.length_cons,hl],.cons ?_ hd,?_⟩
    · intro u hu
      have h₀ : p∉pairs u := fun he => hp (List.mem_flatMap.mpr ⟨u,hu,he⟩)
      have h₁ : q∉pairs u := fun he => hq (List.mem_flatMap.mpr ⟨u,hu,he⟩)
      simp only [pairs,List.mem_cons,List.not_mem_nil,or_false,not_or] at h₀ h₁
      exact ⟨h₀.1,h₀.2,h₁.1,h₁.2⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact hpq
      · exact hc u hu

def packCharge (m K P : Nat) := charge m (861*K+1634+3145*P) K

/-- A single packing is enough against every array of row walls. -/
theorem packed_rows (s : State) (n : Nat) :
    ∃ L, Packed s n L ∧ ∀ m, m≤3 → ∀ D, Spaced D (5+2*m) →
      n < packCharge m (visits Prod.snd D s n) L.length := by
  obtain ⟨L,hl,hc⟩ := packing s n
  refine ⟨L,hl,?_⟩
  intro m hm D h
  have hh : Broken (fun p => ¬D p.2) := by
    intro _ _ B _ _
    obtain ⟨y,hy,hu,hd⟩ := h B
    exact ⟨y,hy,by omega,fun _ _ _ he he' => he' (he.symm ▸ hd)⟩
  have ha := hc _ hh
  change rangeSize s n≤861*sites Prod.snd D s n+1634+3145*L.length at ha
  have := sites_le Prod.snd D s n
  exact Nat.lt_of_lt_of_le (mixed s n h).2 (charge_mono (by omega) (Nat.le_refl _))

theorem many_boxes (h : Spaced D (5+2*m)) (hm : m≤3)
    (hv : visits Prod.snd D s n≤K) {P : Nat} (hn : packCharge m K P≤n) :
    ∃ L, Packed s n L ∧ P<L.length := by
  obtain ⟨L,hl,hc⟩ := packed_rows s n
  refine ⟨L,hl,?_⟩
  apply Nat.lt_of_not_ge
  intro he
  have ht : packCharge m (visits Prod.snd D s n) L.length≤packCharge m K P :=
    charge_mono (by omega) hv
  exact Nat.not_lt_of_ge (Nat.le_trans ht hn) (hc m hm D h)

end
end LangtonsAnt.Picket.Mesh
