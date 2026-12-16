import BasinWharfEdges

/-!
# Western contact via an edge footprint

The width used below is a property of a single column, not an
ambient strip. The sampled endpoints of the shared edges are
strictly before N. The final version permits an arbitrary query
time for the ordinate y if the diameter bound holds at all times.
-/
namespace LangtonsAnt.Basin.Wharf
open Grid

def Slim (s : State) (N : Nat) (X w : Int) : Prop :=
  ∀ ⦃y z⦄, Hit s N X y → Hit s N X z → z≤y+w

variable {s : State} {N : Nat} {X y z w D : Int} {q : Bool}

theorem Slim.signed (h : Slim s N X w) (h₁ : Hit s N X (sign q y))
    (h₂ : Hit s N X (sign q z)) : z≤y+w := by
  cases q
  · exact h h₁ h₂
  have : -y≤ -z+w := h h₂ h₁
  omega

theorem Reach.signed (h : Reach s N X D) (q : Bool) :
    ∃ a b, Edge s N X (sign q a) ∧ Edge s N X (sign q b) ∧ a+D≤b := by
  obtain ⟨lo,hi,h₀,h₁,h₂⟩ := h
  cases q
  · exact ⟨lo,hi,h₀,h₁,h₂⟩
  exact ⟨-hi,-lo,by simpa [sign] using h₁,by simpa [sign] using h₀,by omega⟩

theorem Reach.previous (h : Reach s N X D) (hw : Slim s N X w)
    (hy : Hit s N X (sign q y)) : ∃ z, Hit s N (X-1) (sign q z) ∧ z+D≤y+w := by
  obtain ⟨a,b,ha,hb,hh⟩ := h.signed q
  have := hw.signed hy hb.occupied.2
  exact ⟨a,ha.occupied.1,by omega⟩

theorem Reach.all_times (h : Reach s N X D) (hw : Cone.Thin s w)
    (hy : At s q X y) : ∃ z, Hit s N (X-1) (sign q z) ∧ z+D≤y+w := by
  obtain ⟨a,b,ha,hb,hh⟩ := h.signed q
  obtain ⟨i,_,hi⟩ := hb.occupied.2
  have := hw.signed hy (show At s q X b from ⟨i,hi⟩)
  exact ⟨a,ha.occupied.1,by omega⟩

theorem previous (hs : s.pos.1<X) (he : X+3≤(run s N).pos.1)
    (hc : Clear s N X) (hw : Slim s N X 9) (hy : Hit s N X (sign q y)) :
    ∃ z, Hit s N (X-1) (sign q z) ∧ z≤y+6 := by
  obtain ⟨_,hz,hh⟩ := (four hs he hc).reach.previous hw hy
  exact ⟨_,hz,by omega⟩

theorem tight (hs : s.pos.1<X) (he : X+3≤(run s N).pos.1)
    (hc : Clear s N X) (hw : Cape.Tight s) (hy : At s q X y) :
    ∃ z, Hit s N (X-1) (sign q z) ∧ z≤y+6 := by
  obtain ⟨_,hz,hh⟩ := (four hs he hc).reach.all_times hw.thin hy
  exact ⟨_,hz,by omega⟩

theorem adjacent (hs : s.pos.1<X) (he : X+3≤(run s N).pos.1)
    (hc : Clear s N X) (hw : Slim s N (X-1) w) (hu : Slim s N X w)
    (hy : Hit s N (X-1) y) (hz : Hit s N X z) : ((y-z).natAbs:Int)+3≤2*w := by
  obtain ⟨a,b,ha,hb,hh⟩ := (four hs he hc).reach
  have h₁ := hw ha.occupied.1 hy
  have h₂ := hw hy hb.occupied.1
  have h₃ := hu ha.occupied.2 hz
  have h₄ := hu hz hb.occupied.2
  omega

end LangtonsAnt.Basin.Wharf
