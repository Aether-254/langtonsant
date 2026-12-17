import BasinShoalRound

/-!
# Sum of the exact run tariffs for matching peak phases

On a full circle there is no missing residue and no maximal
linear run. The solid price is used instead; in particular,
k=1 with its sole column occupied has no isolated column.
-/
namespace LangtonsAnt.Basin.Shoal
open Grid Gulf Delta Estuary Strand

structure Quote (s : State) (q : Bool) (P k : Nat) (r d : Int) : Prop where
  exact : price k (columns s q P k r) ≤ (Lagoon.matching s q P k r d).length
  corrected : 11*(phases s q P r 0).length+bonus k (columns s q P k r) ≤
    3*(Lagoon.matching s q P k r d).length+7*(starts k (columns s q P k r)).length
  isolated : 11*(phases s q P r 0).length+2*(alone k (columns s q P k r)).length ≤
    3*(Lagoon.matching s q P k r d).length+7*(starts k (columns s q P k r)).length
  cut : ¬Full k (columns s q P k r) →
    (lines k (columns s q P k r)).Perm (columns s q P k r) ∧
    (accounts s q P k r d).Perm (Lagoon.matching s q P k r d)
  solid : Full k (columns s q P k r) →
    widths k (columns s q P k r) = [] ∧ 11*k≤3*(Lagoon.matching s q P k r d).length

variable {s : State} {q : Bool} {r c d x y z : Int} {P k m n i j : Nat} {l : List Int}

variable {L H t : Int} {T : Nat} {v : Point}

theorem solid (a : 0<k) (p : Profile s q P k r d)
    (u : Full k (columns s q P k r)) :
    11*k≤3*(Lagoon.matching s q P k r d).length := by
  have b := (whole k 0 a).mpr u
  have t := p.solid 0 b
  have nd : (Strand.bill s q P k r d 0 k).Nodup :=
    List.nodup_range.sublist (List.filter_sublist.trans List.filter_sublist)
  have := nd.length_le_of_subset (narrows b (Nat.le_refl _) a)
  omega

theorem quote (a : 0<k) (p : Profile s q P k r d) (w : Wall s q P k r t) :
    Quote s q P k r d := by
  unfold Wall at w
  have u := w.unique
  have h := w.valid
  have b := alone_le h
  have c := w.card
  have cut (g : ¬Full k (columns s q P k r)) :=
    And.intro (partition h u g) (complete a u g d)
  have full (g : Full k (columns s q P k r)) :
      widths k (columns s q P k r) = [] ∧ 11*k≤3*(Lagoon.matching s q P k r d).length := by
    have z := List.eq_nil_of_length_eq_zero (w.zero.mpr (.inr g))
    exact ⟨by rw [widths,z,List.map_nil],solid a p g⟩
  by_cases g : Full k (columns s q P k r)
  · have e := (w.saturated a).mp g
    have v := (full g).2
    have y : bonus k (columns s q P k r)=0 := by rw [bonus,(full g).1];rfl
    exact ⟨by rw [price,ite_eq_left (c.trans e)];omega,by omega,by omega,cut,full⟩
  have f : (columns s q P k r).length≠k := fun eq => g ((w.saturated a).mpr (c.symm.trans eq))
  have y := exact_rebate h u g
  have z := proper a p u g
  exact ⟨by rw [price,ite_eq_right f];exact z,by omega,by omega,cut,full⟩

theorem physical (h : HighwayFrom s T P v) (f : FiniteSupport s.board)
    (p : 0<P) (a : 0<k) (x : v.1=(k:Int)) (d : v.1+sign q v.2=0)
    (e : ∀ i, i<P → L≤rank (run s T) q i ∧ rank (run s T) q i≤H) :
    Quote (run s T) q P k L 1 ∧ Quote (run s T) q P k H (-1) := by
  obtain ⟨z,b⟩ := Strand.physical h f p a x d e
  obtain ⟨u,w,_⟩ := Estuary.physical h f p a x d e
  exact ⟨quote a z u,quote a b w⟩

end LangtonsAnt.Basin.Shoal
