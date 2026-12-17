import BasinCanalSum

/-!
# Matched and all peak phases are distinct accounting quantities

In a completely occupied residue set they coincide, and
there are no starts. This uses the independent cyclic pairing.
-/
namespace LangtonsAnt.Basin.Canal
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina
open Delta Estuary Strand Shoal

variable {s : State} {q : Bool} {r c d x y z X lo : Int} {P k m n i j : Nat} {l : List Int}

def all (s : State) (q : Bool) (P : Nat) (r d : Int) :=
  phases s q P (r+2*d) 0

theorem included (s : State) (q : Bool) (P k : Nat) (r d : Int) :
    Lagoon.matching s q P k r d ⊆ all s q P r d :=
  List.filter_sublist.subset

theorem matched (s : State) (q : Bool) (P k : Nat) (r d : Int) :
    (Lagoon.matching s q P k r d).length ≤ (all s q P r d).length :=
  List.length_filter_le _ _

theorem full (a : 0<k) (g : Full k (columns s q P k r)) (d : Int) :
    Lagoon.matching s q P k r d=all s q P r d := by
  apply List.filter_eq_self.mpr
  intro i _
  exact decide_eq_true (g _ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega)))

def Account (s : State) (q : Bool) (P k : Nat) (r d lo : Int) :=
  let A := (phases s q P r 0).length
  let B := (phases s q P lo 3).length
  let Y := (all s q P r d).length
  let Z := (Lagoon.matching s q P k r d).length
  let l := columns s q P k r
  2*A+Y+Z+3*(starts k l).length≤B+(alone k l).length ∧ Tide.invoice k l+Y≤B+Z

theorem lower (h : March s q P k) (hc : Clear s X)
    (e : ∀ i, i<P → r≤rank s q i) : Account s q P k r 1 r := by
  have t := h.floor e
  have a := residues s q P h.speed r
  have u := Estuary.distinct h t
  dsimp only [Account]
  by_cases g : Full k (columns s q P k r)
  · have w := Estuary.lower h hc e
    have z := w.zero.mpr (.inr g)
    have q1 := Catchment.paired h t
    have q2 := Tide.lower h hc e
    have m := full h.speed g 1
    rw [m] at q1 ⊢
    omega
  have v := (complete h.speed u g 1).length_eq
  have b : (columns s q P k r).length=(phases s q P r 0).length := List.length_map _
  have z := sums h hc t _ (fun _ z => z)
  change (widths k (columns s q P k r)).sum + (accounts s q P k r 1).length +
      3*(starts k (columns s q P k r)).length ≤
    (bank s q P k r).length+(alone k (columns s q P k r)).length ∧
    Tide.invoice k (columns s q P k r) ≤ (widths k (columns s q P k r)).sum+
      (accounts s q P k r 1).length+(bank s q P k r).length at z
  rw [total a u g,b,v] at z
  have i := pool a u
  unfold all
  rw [Int.mul_one]
  omega

theorem upper (h : March s q P k) (f : FiniteSupport s.board)
    (e : ∀ i, i<P → rank s q i≤r) : Account s q P k r (-1) (r-3) := by
  obtain ⟨X,_,c⟩ := DiagonalStrip.fresh_east_cut (finiteSupport_rotate f (Grid.roll q))
  have m (i : Nat) (hi : i<P) : -r≤rank (rotateState (Grid.roll q) s) (!q) i := by
    rw [rank_turned]
    have := e i hi
    omega
  have p := lower h.turned (X:=X) c m
  dsimp only [Account,Tide.invoice,all] at p
  have valid := residues s q P h.speed r
  rw [turn_phases,Int.sub_zero,turn_columns,turn_starts valid,List.length_map,
    Lagoon.turn_matching _ _ _ h.speed,show -r+2*1= -(r+2*(-1)) by omega,turn_phases,
    Int.sub_zero,turn_phases,Tailrace.turn_alone valid,List.length_map,Tide.turn valid] at p
  exact p

end LangtonsAnt.Basin.Canal
