import BasinTierLocal

/-! Genuine distinct-site payments at depths one and three. -/
namespace LangtonsAnt.Basin.Tier

def Group (s : State) (N : Nat) (X : Int) (k : Nat) :=
  ∃ ys : List Int, ys.Nodup ∧ ys.length=k ∧ ∀ y∈ys, Hit s N X y

variable {s : State} {N M k : Nat} {X Y : Int} {L : List Point}

theorem Group.charge (h : Group s N X k) (hL : Covers s M L) (hn : N≤M) :
    k≤bill L X := by
  obtain ⟨ys,hd,rfl,hq⟩ := h
  apply at_least _ _ hd
  intro y hy
  obtain ⟨i,hi,hp⟩ := hq _ hy
  rw [←hp]
  exact hL i (by omega)

theorem pair (hs : s.pos.1<X) (he : X<(run s N).pos.1) : Group s N X 2 := by
  obtain ⟨i,hi,hc⟩ := Spray.crossing hs (by omega : X≤(run s N).pos.1)
  have hi' : i<N := by
    have hx := hc.1
    by_cases h : i=N
    · rw [h] at hx; omega
    · omega
  let y := (run s i).pos.2
  have h0 : Hit s N X y := ⟨i,hi',Prod.ext hc.1 rfl⟩
  obtain ⟨z,hz,hne⟩ : ∃ z, Hit s N X z ∧ z≠y := by
    rcases neighbor hs he h0 with hl|hr
    · exact ⟨_,hl,by omega⟩
    · exact ⟨_,hr,by omega⟩
  refine ⟨[z,y],by simp [hne],rfl,?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl|hw
  · exact hz
  · rw [List.mem_singleton.mp hw];exact h0

theorem three (hs : s.pos.1<X) (hc : Slab s X 1) (he : X<(run s N).pos.1) :
    Group s N X 3 := by
  obtain ⟨z,h₁,h₂,h₃⟩ := triple hs hc he
  refine ⟨[z-1,z,z+1],by simp;omega,rfl,?_⟩
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl <;> assumption

theorem outside (hs : s.pos.1<X) (hc : Slab s X 3) (he : X+3≤(run s N).pos.1)
    (Y : Int) : ∃ z, Hit s N X z ∧ (z<Y ∨ Y+3<z) := by
  apply Classical.byContradiction
  intro h
  apply escapes_four (Y:=Y) hs hc he
  intro z hz
  have hh : ¬(z<Y ∨ Y+3<z) := fun h' => h ⟨z,hz,h'⟩
  omega

theorem five (hs : s.pos.1<X) (hc : Slab s X 3) (he : X+3≤(run s N).pos.1) :
    Group s N X 5 := by
  have hc' : Slab s X 1 := fun p h h' => hc p h (by omega)
  have he' : X<(run s N).pos.1 := by omega
  obtain ⟨z,h₁,h₂,h₃⟩ := triple hs hc' he'
  obtain ⟨u,hu,hou⟩ := outside hs hc he (z-2)
  obtain ⟨v,hv,hov⟩ := outside hs hc he (z-1)
  obtain ⟨w,hw,huw,how⟩ : ∃ w, Hit s N X w ∧ u≠w ∧ (w<z-1 ∨ z+1<w) := by
    by_cases heq : u=v
    · rcases neighbor hs he' hu with h|h
      · exact ⟨u-1,h,by omega,by omega⟩
      · exact ⟨u+1,h,by omega,by omega⟩
    exact ⟨v,hv,heq,by omega⟩
  refine ⟨[u,w,z-1,z,z+1],by simp;omega,rfl,?_⟩
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> assumption

end LangtonsAnt.Basin.Tier
