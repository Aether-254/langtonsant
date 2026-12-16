import BasinDuoMatch

/-!
# The matching on the actual queried roster

The west-most column may have its selected partner one column
outside the counted slab. All other columns have an in-roster
partner. Selection requires the checkerboard rule, not merely
the geometric coincidence of four points.
-/
namespace LangtonsAnt.Basin.Duo
open Grid Flood

def Selected (s : State) (N : Nat) (c d : Int) :=
  ∃ y, Ends s N c y ∧ Ends s N d y ∧ mate s c y=d

variable {s : State} {N : Nat} {c d e A B y : Int} {W : List Int}

theorem Selected.symm (h : Selected s N c d) : Selected s N d c := by
  obtain ⟨y,hy,hd,rfl⟩ := h
  exact ⟨y,hd,hy,involution _ _ _⟩

theorem Selected.unique (h : Selected s N c d) (h' : Selected s N c e)
    (hw : Wharf.Slim s N c 9) : d=e := by
  obtain ⟨_,hy,_,rfl⟩ := h
  obtain ⟨_,hz,_,rfl⟩ := h'
  exact hy.partner_unique hz hw

theorem Selected.near (h : Selected s N c d) : d=c-1 ∨ d=c+1 := by
  obtain ⟨y,_,_,rfl⟩ := h
  exact (mate_side _ _ _).symm

theorem restore (hc : Cone.Shelf.Fresh s N A)
    (h : Ends (Spray.Erased s A) N c y) : Ends s N c y := by
  obtain ⟨⟨i,hi,ha⟩,⟨j,hj,hb⟩⟩ := h
  exact ⟨⟨i,hi,(hc.same i (by omega)).trans ha⟩,⟨j,hj,(hc.same j (by omega)).trans hb⟩⟩

theorem relation (hs : s.pos.1<A) (he : Spray.First s (B+12) N)
    (hc : ∀ i, i<N → A≤(run s i).pos.1 → (run s i).pos.1<B+12 →
      s.board (run s i).pos=false) (hw : Limit s N A B) (hl : Roster s N A B W)
    (hm : c∈W) :
    ∃ d, Selected s N c d ∧ (d∈W ∨ c=A ∧ d=A-1) ∧
      ∀ e, Selected s N c e → e=d := by
  have hf : Cone.Shelf.Fresh s N A := fun i hi hx => hc i hi hx (he.2 i hi)
  have h := transfer hs hf (Int.le_of_eq he.1.symm) hw hl
  have he' : Spray.First (Spray.Erased s A) (B+12) N := by
    refine ⟨by rw [←hf.same N (Nat.le_refl _)];exact he.1,?_⟩
    intro i hi
    rw [←hf.same i (by omega)]
    exact he.2 i hi
  obtain ⟨h₀,h₁,hc'⟩ := (hl.2 _).mp hm
  obtain ⟨y,hy⟩ := ends hc'
  have hy' : Ends (Spray.Erased s A) N c y := ⟨hf.copy hy.1,hf.copy hy.2⟩
  have := h.west
  obtain ⟨hu,hp⟩ := hy'.pair he' (by omega) (fun p hp => h.white _ (by omega)) (h.cap _ h₀ h₁)
  let d := mate (Spray.Erased s A) c y
  have hd : Selected s N c d := ⟨_,hy,restore hf hp,rfl⟩
  refine ⟨d,hd,?_,fun _ hh => hh.unique hd (hw _ h₀ h₁)⟩
  by_cases hh : A≤d
  · exact .inl ((hl.2 d).mpr ⟨hh,hu,(restore hf hp).nine⟩)
  have := hd.near
  exact .inr ⟨by omega,by omega⟩

end LangtonsAnt.Basin.Duo
