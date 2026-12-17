import BasinStrandProject

/-!
# A lower bound per cyclic subrun

A block need not be maximal. A margin of one selected column on
each side improves its endpoint allowance from seven to four.
Only the m central columns are projected; m+2 can exceed k.
-/
namespace LangtonsAnt.Basin.Strand
open Grid Gulf Pier Jetty Buoy Quay Marina Delta Estuary

structure Profile (s : State) (q : Bool) (P k : Nat) (r d : Int) : Prop where
  plain : ∀ c m, 1≤m → m≤k → Block k (columns s q P k r) c m →
    Dike.peaks m ≤ (bill s q P k r d c m).length
  inside : ∀ c m, 1≤m → m≤k → Block k (columns s q P k r) (c-1) (m+2) →
    11*m ≤ 3*(bill s q P k r d c m).length+4
  solid : ∀ c, Block k (columns s q P k r) c k →
    11*k ≤ 3*(bill s q P k r d c k).length

variable {s : State} {q : Bool} {r c d x y X : Int} {P k m n i j b : Nat} {l : List Int}

theorem plain (h : March s q P k) (hc : Clear s X) (t : ∀ i, r≤rank s q i)
    (a : 1≤m) (w : m≤k) (u : Block k (columns s q P k r) c m) :
    Dike.peaks m ≤ (bill s q P k r 1 c m).length := by
  obtain ⟨x,e,g⟩ := lift h hc t u
  exact projected h w e (Dike.high g a)

theorem inside (h : March s q P k) (hc : Clear s X) (t : ∀ i, r≤rank s q i)
    (w : m≤k) (u : Block k (columns s q P k r) (c-1) (m+2)) :
    11*m ≤ 3*(bill s q P k r 1 c m).length+4 := by
  obtain ⟨x,e,g⟩ := lift h hc t u
  obtain ⟨j,p,l⟩ := Dike.interior g (t:=x+1) (n:=m) (by omega) (by omega)
  have eq : (x+1)%(k:Int)=c%(k:Int) := by
    rw [Int.add_emod,e,←Int.add_emod,show c-1+1=c by omega]
  have := projected h w eq p
  unfold Dike.V at l
  have := Levee.range s q (x+1+m) (r-(x+1+m))
  have := Levee.range s q (x+1) (r-(x+1))
  omega

theorem lower (h : March s q P k) (hc : Clear s X)
    (e : ∀ i, i<P → r≤rank s q i) : Profile s q P k r 1 := by
  refine ⟨fun _ _ a w u => plain h hc (h.floor e) a w u,
    fun _ _ _ w u => inside h hc (h.floor e) w u,?_⟩
  intro c b
  have t := (whole k c h.speed).mp b
  have u := Estuary.lower h hc e
  unfold Wall at u
  have z := (Lagoon.lower h hc e).whole.sharp
  rw [(u.saturated h.speed).mp t,u.zero.mpr (.inr t)] at z
  rw [block_filter _ _ _ h.speed]
  omega

end LangtonsAnt.Basin.Strand
