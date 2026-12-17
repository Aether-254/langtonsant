import BasinShoalReport

/-!
# From a missing wall residue to a missing physical neighbor

Here the residue list must come from *all* P phases at the wall,
not an arbitrary partial contact list. Chronology starts at the
specified translating state, including phase zero.
-/
namespace LangtonsAnt.Basin.Spit
open Grid Gulf Delta Estuary Strand Shoal

def Free (k : Nat) (l : List Int) (c : Int) :=
  Block k l c 1 ∧ (c-1)%(k:Int)∉l ∧ (c+1)%(k:Int)∉l

def Three (s : State) (q : Bool) (P k : Nat) (r d : Int) :=
  ∀ c, Free k (columns s q P k r) c → 3≤(Strand.bill s q P k r d c 1).length

variable {s : State} {q : Bool} {r c d x y z X : Int} {P k m n i j : Nat} {l : List Int}

theorem represented (h : March s q P k) (a : At s q x (r-x)) :
    x%(k:Int)∈columns s q P k r := by
  obtain ⟨i,p,v⟩ := at_rank a
  obtain ⟨u,t⟩ := Strand.phase h i
  rw [←p,u,Int.natCast_mul,Int.add_mul_emod_self_right]
  exact List.mem_map.mpr ⟨i%P,low.mpr ⟨Nat.mod_lt i h.length,by omega⟩,rfl⟩

theorem absent (h : March s q P k) (n : x%(k:Int)∉columns s q P k r) :
    ∀ y : Int, y%(k:Int)=x%(k:Int) → ¬At s q y (r-y) := by
  intro y e t
  exact n (e ▸ represented h t)

theorem line (h : March s q P k) (hc : Clear s X) (t : ∀ i, r≤rank s q i)
    (u : Free k (columns s q P k r) c) :
    ∃ x : Int, x%(k:Int)=c%(k:Int) ∧ Buoy.Line s q x r 1 := by
  obtain ⟨x,e,g⟩ := Strand.lift h hc t u.1
  refine ⟨x,e,g.chain,?_,?_,missing t (by omega),missing t (by omega)⟩
  · apply absent h u.2.1
    rw [Int.sub_emod,e,←Int.sub_emod]
  apply absent h u.2.2
  rw [Int.natCast_one,Int.add_emod,e,←Int.add_emod]

theorem lower (h : March s q P k) (hc : Clear s X)
    (e : ∀ i, i<P → r≤rank s q i) : Three s q P k r 1 := by
  intro c u
  obtain ⟨x,v,p⟩ := line h hc (h.floor e) u
  exact projected h h.speed v p.single

end LangtonsAnt.Basin.Spit
