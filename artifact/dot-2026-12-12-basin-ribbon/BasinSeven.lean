import BasinRibbon

/-!
# A six-height column forces the next column to pay eight

All alternatives use the same prefix of the original walk. The
eight witnesses are not required to occur *after* the six witnesses.
-/
namespace LangtonsAnt.Basin.Ribbon

def Checked : Prop := ∀ a : Int, 0≤a → a≤1 → ∃ bank, Valid bank a=true

variable {s : State} {N k : Nat} {X Y a : Int}

theorem Checked.fan (tab : Checked) (hs : s.pos.1<X) (hc : Clear s X)
    (he : X+9≤(run s N).pos.1) (hm : ¬Many s N X 7) :
    ∃ Y, Band s N X Y 5 ∧ Eight s N X Y ((axisParity s-X-Y-1)%2) := by
  obtain ⟨Y,hi⟩ := block hs hc he hm
  obtain ⟨bank,hv⟩ := tab ((axisParity s-X-Y-1)%2) (by omega) (by omega)
  exact ⟨Y,hi,guaranteed hs hc he hi rfl hv⟩

theorem Eight.many (h : Eight s N X Y a) : Many s N (X+1) 8 := by
  let g := fun j : Nat => Y+a-1+j
  refine ⟨(List.range 8).map g,?_,by simp,?_⟩
  · apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp
    intro j l hj he
    unfold g at he
    omega
  · intro y hy
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    exact h _ (List.mem_range.mp hj)

theorem Checked.ladder (tab : Checked) (hs : s.pos.1<X)
    (hc : Clear s X) (he : X+9≤(run s N).pos.1) :
    Many s N X 7 ∨ Many s N (X+1) 8 := by
  by_cases h : Many s N X 7
  · exact Or.inl h
  obtain ⟨_,_,hf⟩ := tab.fan hs hc he h
  exact Or.inr hf.many

end LangtonsAnt.Basin.Ribbon

namespace LangtonsAnt.Basin

variable {s : State} {N k : Nat} {X : Int} {L : List Point}

theorem Many.charge (h : Many s N X k) (hc : Covers s N L) : k≤bill L X := by
  obtain ⟨ys,hn,rfl,hy⟩ := h
  apply at_least _ _ hn
  intro y h
  obtain ⟨i,hi,hp⟩ := hy _ h
  rw [←hp]
  exact hc _ hi

theorem Ribbon.Checked.near (tab : Ribbon.Checked) (hs : s.pos.1<X)
    (hc : Clear s X) (he : X+9≤(run s N).pos.1) (hL : Covers s N L) :
    6≤bill L X ∧ (7≤bill L X ∨ 8≤bill L (X+1)) :=
  ⟨column hs hc he hL,(tab.ladder hs hc he).imp (fun h => h.charge hL) (fun h => h.charge hL)⟩

end LangtonsAnt.Basin
