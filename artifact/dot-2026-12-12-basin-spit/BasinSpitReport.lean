import BasinSpitTight

/-!
# Improved peak tariff and its equality restriction

A selected residue without either cyclic neighbor represents a true
physical singleton. Add one phase per such run to Shoal's bound.
-/
namespace LangtonsAnt.Basin.Spit
open Grid Gulf Delta Estuary Strand Shoal

structure Bounds (k : Nat) (l : List Int) (A Z : Nat) : Prop where
  exact : price k l+(alone k l).length≤Z
  corrected : 11*A+bonus k l+3*(alone k l).length≤3*Z+7*(starts k l).length
  isolated : 11*A+5*(alone k l).length≤3*Z+7*(starts k l).length
  spread : 5*A+imbalance k l≤2*Z
  basic : 5*A≤2*Z
  strict : Full k l → 5*A<2*Z

structure Scored (s : State) (q : Bool) (P k : Nat) (r d : Int) : Prop where
  singleton : Three s q P k r d
  bound : Bounds k (columns s q P k r) (phases s q P r 0).length
    (Lagoon.matching s q P k r d).length
  empty : columns s q P k r=[] → phases s q P r 0=[] ∧ Lagoon.matching s q P k r d=[]
  equality : 2*(Lagoon.matching s q P k r d).length=5*(phases s q P r 0).length →
    ¬Full k (columns s q P k r) ∧
    (phases s q P r 0).length=2*(starts k (columns s q P k r)).length ∧
    (∀ c, c∈starts k (columns s q P k r) →
      extent k (columns s q P k r) c=2 ∧
      (Strand.bill s q P k r d c 2).length=5)

variable {s : State} {q : Bool} {r c d x y z X : Int} {P k m n i j : Nat} {l : List Int}

variable {L H t : Int} {T : Nat} {v : Point}

theorem bound (a : 0<k) (p : Profile s q P k r d) (y : Three s q P k r d)
    (w : Wall s q P k r t) :
    Bounds k (columns s q P k r) (phases s q P r 0).length
      (Lagoon.matching s q P k r d).length := by
  unfold Wall at w
  have u := w.unique
  have h := w.valid
  have b := alone_le h
  have c := w.card
  by_cases g : Full k (columns s q P k r)
  · have e := (w.saturated a).mp g
    have t := Shoal.solid a p g
    have v := List.eq_nil_of_length_eq_zero (w.zero.mpr (.inr g))
    have z : bonus k (columns s q P k r)=0 := by rw [bonus,widths,v];rfl
    have i : imbalance k (columns s q P k r)=0 := by rw [imbalance,widths,v];rfl
    refine ⟨?_,by omega,by omega,by omega,by omega,fun _ => by omega⟩
    rw [price,ite_eq_left (c.trans e)]
    omega
  have j : (columns s q P k r).length≠k := fun eq => g ((w.saturated a).mpr (c.symm.trans eq))
  have z := proper a p y u g
  have v := exact_rebate h u g
  have m := estimate h u g
  exact ⟨by rw [price,ite_eq_right j];exact z,by omega,by omega,by omega,by omega,
    fun f => False.elim (g f)⟩

theorem score (a : 0<k) (p : Profile s q P k r d) (y : Three s q P k r d)
    (w : Wall s q P k r t) : Scored s q P k r d := by
  have b := bound a p y w
  unfold Wall at w
  refine ⟨y,b,?_,?_⟩
  · intro h
    have c := w.card
    rw [h,List.length_nil] at c
    exact ⟨List.eq_nil_of_length_eq_zero c.symm,empty h d⟩
  intro e
  have g : ¬Full k (columns s q P k r) := fun f => by have := b.strict f;omega
  have t := b.spread
  rw [←w.card] at e ⊢
  exact ⟨g,pairs a p w.unique g (by rw [w.card] at e;omega) e⟩

theorem physical (h : HighwayFrom s T P v) (f : FiniteSupport s.board)
    (p : 0<P) (a : 0<k) (x : v.1=(k:Int)) (d : v.1+sign q v.2=0)
    (e : ∀ i, i<P → L≤rank (run s T) q i ∧ rank (run s T) q i≤H) :
    Scored (run s T) q P k L 1 ∧ Scored (run s T) q P k H (-1) := by
  have m := onward h p a x d
  have t := finiteSupport_run s f T
  obtain ⟨X,_,c⟩ := DiagonalStrip.fresh_east_cut t
  obtain ⟨z,b⟩ := Strand.physical h f p a x d e
  obtain ⟨u,w,_⟩ := Estuary.physical h f p a x d e
  exact ⟨score a z (lower m (X:=X) c (fun i hi => (e i hi).1)) u,
    score a b (upper m t (fun i hi => (e i hi).2)) w⟩

end LangtonsAnt.Basin.Spit
