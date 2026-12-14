import MultiTrigger

/-!
# Eleven nearby transverse residues before a first passage
-/

namespace LangtonsAnt.AxialTen.Local

variable {X : Int} {s : State} {n : Nat}

/-- Under the sole geometric entrance and exit conditions, all eleven
residues occur in a centered face box or that box has a queried site
that was initially black. The common time t and center are selected
before asking for the individual residues. -/
theorem face_residues (hw : s.pos.1<X) (he : X+21≤(run s n).pos.1) :
    ∃ t, t<n ∧ (run s t).pos.1=X+20 ∧ (run s (t+1)).pos.1=X+21 ∧
      (run s (t+1)).pos.2=(run s t).pos.2 ∧
      ∀ r : Int, ∃ i, i≤t ∧ X≤(run s i).pos.1 ∧ (run s i).pos.1<X+21 ∧
        (run s t).pos.2-10≤(run s i).pos.2 ∧ (run s i).pos.2≤(run s t).pos.2+10 ∧
        ((run s i).pos.2%11=r%11 ∨ s.board (run s i).pos=true) := by
  obtain ⟨t,ht,hx,hx',hy,hf⟩ := face hw he
  refine ⟨t,ht,hx,hx',hy,?_⟩
  intro r
  let k := ((run s t).pos.2-r)%11
  by_cases hk : k=0
  · unfold k at hk
    exact ⟨t,by omega,by omega,by omega,by omega,by omega,Or.inl (by omega)⟩
  obtain ⟨i,hi,hl,hu,hg⟩ := hf ((run s t).pos.2-k+1)
    (by unfold Inside k;unfold k at hk;omega)
  unfold Inside k at hg
  unfold k at hk
  refine ⟨i,hi,hl,hu,?_,?_,?_⟩
  · omega
  · omega
  · rcases hg with h|h|h
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr h.2

/-- Only the colors at actually queried sites in the slab are restricted. -/
theorem fresh_residues (hw : s.pos.1<X) (he : X+21≤(run s n).pos.1)
    (hz : ∀ i, i<n → X≤(run s i).pos.1 → (run s i).pos.1<X+21 →
      s.board (run s i).pos=false) :
    ∃ t, t<n ∧ (run s t).pos.1=X+20 ∧
      ∀ r : Int, ∃ i, i≤t ∧ X≤(run s i).pos.1 ∧ (run s i).pos.1<X+21 ∧
        (run s t).pos.2-10≤(run s i).pos.2 ∧ (run s i).pos.2≤(run s t).pos.2+10 ∧
        (run s i).pos.2%11=r%11 := by
  obtain ⟨t,ht,hx,_,_,hf⟩ := face_residues hw he
  refine ⟨t,ht,hx,?_⟩
  intro r
  obtain ⟨i,hi,hl,hu,hyl,hyu,h⟩ := hf r
  exact ⟨i,hi,hl,hu,hyl,hyu,h.resolve_right (by rw [hz i (by omega) hl hu];decide)⟩

theorem fresh_card (hw : s.pos.1<X) (he : X+21≤(run s n).pos.1)
    (hz : ∀ i, i<n → X≤(run s i).pos.1 → (run s i).pos.1<X+21 →
      s.board (run s i).pos=false)
    (rows : List Int) (hc : ∀ i, i<n → X≤(run s i).pos.1 → (run s i).pos.1<X+21 →
      (run s i).pos.2∈rows) : 11≤rows.length := by
  obtain ⟨t,ht,_,hf⟩ := fresh_residues hw he hz
  have hsub : List.range 11 ⊆ rows.map (fun y => (y%11).toNat) := by
    intro r hr
    obtain ⟨i,hi,hl,hu,_,_,h⟩ := hf r
    have := List.mem_range.mp hr
    exact List.mem_map.mpr ⟨_,hc i (by omega) hl hu,by omega⟩
  have hh := List.nodup_range.length_le_of_subset hsub
  rwa [List.length_range,List.length_map] at hh

end LangtonsAnt.AxialTen.Local
