import BasinPierWedge

/-!
# The one-contact alternative

A single exposed neighbor forces one white event and no earlier
visit. As in the two-contact film, there may be one trailing black.
The two-contact condition here excludes neither remote points nor
the possibility that the trace later leaves the region forever.
-/
namespace LangtonsAnt.Basin.Pier
open Grid Cone Cape

def Lone (s : State) (q : Bool) (x y : Int) (i : Nat) :=
  Hit s q x y i false ∧ (∀ n, Touch s q x (y+1) n → i≤n) ∧ Ending s q x y i

variable {s : State} {q : Bool} {x y : Int} {i k j : Nat}

theorem Exposed.only_south (e : Exposed s q x y)
    (u : At s q x y) (v : ¬At s q (x-1) (y+1)) :
    ∃ i, Lone s q x y i ∧ South s q x y i ∧ Right s q x y i := by
  obtain ⟨h,i,p,a⟩ := e.south u
  have one (n : Nat) (b : Hit s q x y n false) : n=i := by
    rcases (h.ports b.here).1.mp b.color with c|c
    · exact h.unique_south b p c a
    exact False.elim (v ⟨_,c⟩)
  refine ⟨i,⟨p,h.single one⟩,a,?_⟩
  rcases h.white p with ⟨_,r⟩ | ⟨n,_⟩
  · exact r
  exact False.elim (a.no_north n)

theorem Exposed.only_west (e : Exposed s q x y)
    (u : ¬At s q x y) (v : At s q (x-1) (y+1)) :
    ∃ i, Lone s q x y i ∧ North s q x y i ∧ West s q x y i := by
  obtain ⟨h,i,p,a⟩ := e.west v
  have one (n : Nat) (b : Hit s q x y n false) : n=i := by
    rcases (h.ports b.here).1.mp b.color with c|c
    · exact False.elim (u ⟨_,c⟩)
    exact h.unique_west b p c a
  refine ⟨i,⟨p,h.single one⟩,?_,a⟩
  rcases h.white p with ⟨_,r⟩ | ⟨n,_⟩
  · exact False.elim (a.no_right r)
  exact n

theorem Film.three (f : Film s q x y i k j) : Thrice s q x (y+1) := by
  have := f.ordered
  exact ⟨i,k,j,by omega,by omega,by omega,((f.white i).mpr (.inl rfl)).here,
    ((f.black k (by omega)).mpr rfl).here,((f.white j).mpr (.inr rfl)).here⟩

theorem Exposed.two (e : Exposed s q x y) (u : At s q x y) (v : At s q (x-1) (y+1)) :
    Thrice s q x (y+1) ∧ Twice s q x (y+2) ∧ Twice s q (x+1) (y+1) := by
  obtain ⟨_,_,_,f⟩ := e.paired.mp ⟨u,v⟩
  exact ⟨f.three,f.exterior (e.south u).1⟩

end LangtonsAnt.Basin.Pier
