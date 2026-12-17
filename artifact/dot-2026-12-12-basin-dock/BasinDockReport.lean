import BasinDockWrap

/-!
# Necessary local and cyclic chronology for a tight wall pair

The earlier contact is the western one at the lower wall for
q=false and at the upper wall for q=true. In the other two
cases it is the eastern one. The two contacts are six ticks
apart along the forward cyclic clock, including on a wrap.
-/
namespace LangtonsAnt.Basin.Dock
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina

open Delta Estuary Strand
variable {s : State} {q : Bool} {x y r c X : Int} {i j n P k : Nat} {l : List Int}

variable {T : Nat} {v : Point} {L H d lo : Int} {rev : Bool}

def Result (s : State) (q : Bool) (P k : Nat) (r c : Int) (rev : Bool) :=
  16≤P ∧ ∃ x n, x%(k:Int)=c%(k:Int) ∧ Timed s q r x rev n ∧
    Wrapped s q P k r c rev (n%P)

structure Rule (s : State) (q : Bool) (P k : Nat) (r d : Int) (rev : Bool) : Prop where
  pair : ∀ c, Shoal.Maximal k (columns s q P k r) c 2 →
    (Strand.bill s q P k r d c 2).length≤5 → Result s q P k r c rev
  equality : 2*(Lagoon.matching s q P k r d).length=5*(phases s q P r 0).length →
    ∀ c, c∈starts k (columns s q P k r) → Result s q P k r c rev

theorem long (u : Shoal.Maximal k (columns s q P k r) c 2)
    (w : Wall s q P k r lo) : 16≤P := by
  unfold Wall at w
  have p := Shoal.line_valid u
  have y := p.1.length_le_of_subset p.2.1
  rw [Shoal.line,List.length_map,List.length_range,w.card] at y
  have t := w.base
  have b : (phases s q P lo 3).length≤P := by
    unfold phases
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
  omega

theorem rule (h : March s q P k) (g : HighwayFrom s 0 P v)
    (w : Wall s q P k r lo) (u : Spit.Scored s q P k r d)
    (lift : ∀ c, 2≤k → Twin k (columns s q P k r) c →
      (Strand.bill s q P k r d c 2).length≤5 →
      ∃ x n, x%(k:Int)=c%(k:Int) ∧ Timed s q r x rev n) :
    Rule s q P k r d rev := by
  have pair (c : Int) (b : Shoal.Maximal k (columns s q P k r) c 2)
      (p : (Strand.bill s q P k r d c 2).length≤5) : Result s q P k r c rev := by
    have a := long b w
    have t : Twin k (columns s q P k r) c :=
      ⟨b.slab,(start_mem.mp b.first).2,b.gap⟩
    obtain ⟨x,n,f,s⟩ := lift c (Nat.le_of_lt b.short) t p
    exact ⟨a,x,n,f,s,wrap h g (by omega) f s⟩
  refine ⟨pair,?_⟩
  intro e c hc
  obtain ⟨m,t⟩ := (u.equality e).2.2 c hc
  have b := Shoal.maximal (residues s q P h.speed r) hc
  rw [m] at b
  exact pair c b (Nat.le_of_eq t)

theorem physical (h : HighwayFrom s T P v) (f : FiniteSupport s.board)
    (p : 0<P) (a : 0<k) (x : v.1=(k:Int)) (d : v.1+sign q v.2=0)
    (e : ∀ i, i<P → L≤rank (run s T) q i ∧ rank (run s T) q i≤H) :
    Rule (run s T) q P k L 1 q ∧ Rule (run s T) q P k H (-1) (!q) := by
  have m := onward h p a x d
  have t := finiteSupport_run s f T
  have g : HighwayFrom (run s T) 0 P v := by
    intro n _
    simp only [←run_add,←Nat.add_assoc]
    exact h (T+n) (by omega)
  obtain ⟨X,_,c⟩ := DiagonalStrip.fresh_east_cut t
  obtain ⟨z,b⟩ := Spit.physical h f p a x d e
  obtain ⟨u,w,_⟩ := Estuary.physical h f p a x d e
  exact ⟨rule m g u z (fun _ => lower m (X:=X) c (fun i hi => (e i hi).1)),
    rule m g w b (fun _ => upper m t (fun i hi => (e i hi).2))⟩

end LangtonsAnt.Basin.Dock
