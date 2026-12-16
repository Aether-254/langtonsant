import BasinReedAxis

/-!
# A finite set of exceptional sites makes no difference

On any board a recurrent site forces recurrent, widely separated
points arbitrarily far away on a single column or a single row.
Otherwise the head eventually avoids every prescribed finite list.
Thus the eventual axial cap is unchanged by ignoring such a list.
-/
namespace LangtonsAnt.Basin.Reed
open Grid

def Away (s : State) (w : Nat) (F : List Point) : Prop :=
  ∃ T, ∀ i j, T≤i → i<j → (run s i).pos∉F → (run s j).pos∉F →
    ¬Cape.Apart (w+1) (run s i).pos (run s j).pos

variable {s : State} {w : Nat} {F : List Point}

theorem Away.transient (h : Away s w F) : ¬∃ p, Hot s p := by
  rintro ⟨p,hp⟩
  obtain ⟨T,hn⟩ := h
  obtain ⟨B,hB⟩ := Grid.bound F
  obtain ⟨u,v,hu,hv,h₁,h₂,hh⟩ := hp.separated B w
  obtain ⟨i,hi,he⟩ := hu T
  obtain ⟨j,hj,hj'⟩ := hv (i+1)
  have h₀ := hn i j hi hj
  dsimp only at he hj'
  rw [he,hj'] at h₀
  exact h₀ (fun hm => by have := hB _ hm;omega) (fun hm => by have := hB _ hm;omega)
    (by unfold Cape.Apart;omega)

theorem away_iff : Away s w F ↔ Tail s w := by
  constructor
  · intro h
    have hr := h.transient
    obtain ⟨T,h⟩ := h
    obtain ⟨N,hN⟩ := recurrent_tail (fun i => (run s i).pos) F
    have out (i : Nat) (hi : max N T ≤ i) : (run s i).pos∉F :=
      fun hm => hr ⟨_,hN i (by omega) hm⟩
    refine tail_iff.mpr ⟨max N T,?_⟩
    intro i j hi hj hu
    by_cases hlt : i<j
    · exact h i j (by omega) hlt (out i hi) (out j hj) hu
    by_cases he : i=j
    · subst j;unfold Cape.Apart at hu;omega
    exact h j i (by omega) (by omega) (out j hj) (out i hi) (by unfold Cape.Apart at *;omega)
  intro h
  obtain ⟨T,h⟩ := tail_iff.mp h
  exact ⟨T,fun i j hi hj _ _ => h i j hi (by omega)⟩

theorem outside_iff : ¬Tail s w ↔
    ∀ (F : List Point) (T : Nat), ∃ i j, T≤i ∧ i<j ∧ (run s i).pos∉F ∧
      (run s j).pos∉F ∧ Cape.Apart (w+1) (run s i).pos (run s j).pos := by
  constructor
  · intro hn F T
    apply Classical.byContradiction
    intro hf
    exact hn ((away_iff (F:=F)).mp ⟨T,fun i j hi hj hu hv hp => hf ⟨i,j,hi,hj,hu,hv,hp⟩⟩)
  intro h ht
  obtain ⟨T,hT⟩ := (away_iff (F:=[])).mpr ht
  obtain ⟨i,j,hi,hj,hu,hv,hp⟩ := h [] T
  exact hT i j hi hj hu hv hp

end LangtonsAnt.Basin.Reed
