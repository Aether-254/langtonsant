import EndsCover

/-!
# Ordered nearby contacts between the two endpoint boards

Fix any two colors. A guard list may meet either end of each qualifying
contact. The chosen end need not be consistent across contacts.
-/

namespace LangtonsAnt.Picket.Mesh
open Mouth.Pocket.Ten (trace rangeSize)
open Mouth.Pocket.Ten.Track (seen seen_mem)
open AxialTen.Local (Close)
open Bent (rotated_trace exterior)

variable {s : State} {n : Nat} {b c : Bool} {G : List Point}

/-- Two sites in the same rotated 43 by 19 rectangle satisfy this
relation. In particular they are within 42 on *both* axes and within
18 on at least one axis. -/
def Across (p q : Point) : Prop :=
  p.1-42≤q.1 ∧ q.1≤p.1+42 ∧ p.2-42≤q.2 ∧ q.2≤p.2+42 ∧
    ((p.1-18≤q.1 ∧ q.1≤p.1+18) ∨ (p.2-18≤q.2 ∧ q.2≤p.2+18))

theorem across {p q z : Point} {d : Direction}
    (hp : Close z (rotatePoint d p)) (hq : Close z (rotatePoint d q)) :
    Across p q := by
  unfold Across
  cases d <;> simp only [Close,rotatePoint] at hp hq <;> omega

/-- Witness times j and k leave a strict intermediate index. The two
sites may coincide if that site is revisited. -/
def Contact (s : State) (n : Nat) (b c : Bool) (p q : Point) : Prop :=
  Across p q ∧ s.board p=b ∧ (run s n).board q=c ∧
    ∃ j k, j+2≤k ∧ k<n ∧ trace s j=p ∧ trace s k=q

def Meets (s : State) (n : Nat) (b c : Bool) (G : List Point) : Prop :=
  ∀ p q, Contact s n b c p q → p∈G ∨ q∈G

theorem Meets.guards (hg : Meets s n b c G) : Guards s n G := by
  intro d i _ h
  obtain ⟨j,hj,hh,hb,ho⟩ := h.1 b
  obtain ⟨k,hk,hkn,hh',hc,ho'⟩ := h.2 c
  rw [rotated_trace] at hh' hh
  rw [rotated_trace] at ho ho' hb hc
  rw [rotate_run] at hc
  simp only [rotateState,rotatePoint_inverse] at hb hc
  have hx : Across (trace s j) (trace s k) := by
    apply across (z:=rotatePoint d (trace s i)) (d:=d)
    · rw [rotated_trace] at hh
      exact hh
    · rw [rotated_trace] at hh'
      exact hh'
  rcases hg _ _ ⟨hx,hb,hc,j,k,by omega,hkn,rfl,rfl⟩ with h₀|h₁
  · exact ho (List.mem_map.mpr ⟨_,h₀,rfl⟩)
  · exact ho' (List.mem_map.mpr ⟨_,h₁,rfl⟩)

noncomputable section
open scoped Classical

def sources (s : State) (n : Nat) (b c : Bool) : List Point :=
  (seen (trace s) n).filter (fun p => decide (∃ q, Contact s n b c p q))

def sinks (s : State) (n : Nat) (b c : Bool) : List Point :=
  (seen (trace s) n).filter (fun q => decide (∃ p, Contact s n b c p q))

theorem sources_meet (s : State) (n : Nat) (b c : Bool) :
    Meets s n b c (sources s n b c) := by
  intro p q h
  obtain ⟨j,k,hj,hk,he,_⟩ := h.2.2.2
  exact Or.inl (List.mem_filter.mpr ⟨seen_mem.mpr ⟨j,by omega,he⟩,decide_eq_true ⟨q,h⟩⟩)

theorem sinks_meet (s : State) (n : Nat) (b c : Bool) :
    Meets s n b c (sinks s n b c) := by
  intro p q h
  obtain ⟨_,k,_,hk,_,he⟩ := h.2.2.2
  exact Or.inr (List.mem_filter.mpr ⟨seen_mem.mpr ⟨k,hk,he⟩,decide_eq_true ⟨p,h⟩⟩)

def budget (s : State) (n : Nat) (b c : Bool) :=
  min (sources s n b c).length (sinks s n b c).length

theorem budget_guard (s : State) (n : Nat) (b c : Bool) :
    ∃ G, Guards s n G ∧ G.length=budget s n b c := by
  unfold budget
  by_cases h : (sources s n b c).length ≤ (sinks s n b c).length
  · exact ⟨_,(sources_meet s n b c).guards,(Nat.min_eq_left h).symm⟩
  · exact ⟨_,(sinks_meet s n b c).guards,(Nat.min_eq_right (by omega)).symm⟩

theorem contact_range (s : State) (n : Nat) (b c : Bool)
    {S : Point → Prop} (h : Admissible S) :
    rangeSize s n ≤ 861*(exterior S s n).length+817*(budget s n b c+2) := by
  obtain ⟨G,hg,he⟩ := budget_guard s n b c
  rw [←he]
  exact guarded_range h hg

end
end LangtonsAnt.Picket.Mesh
