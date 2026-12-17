import BasinEstuaryTurn

/-!
# Repeated wall pressure by exact cyclic starts

Use physical x residues modulo k for both walls. The bound applies
to any signed diagonal translating tail, and the single-wall
statement needs no separation between the two walls.
-/
namespace LangtonsAnt.Basin.Estuary
open Grid Gulf Pier Jetty Buoy Quay Marina Delta

structure Price (k A B : Nat) (l : List Int) : Prop where
  valid : Residues k l
  unique : l.Nodup
  card : l.length=A
  space : A+(starts k l).length≤k
  zero : (starts k l).length=0 ↔ l=[] ∨ Full k l
  base : 8*A≤B
  extra : 28*A≤3*B+8*(starts k l).length

def Wall (s : State) (q : Bool) (P k : Nat) (r lo : Int) : Prop :=
  Price k (phases s q P r 0).length (phases s q P lo 3).length (columns s q P k r)

def runs (s : State) (q : Bool) (P k : Nat) (L H : Int) :=
  (starts k (columns s q P k L)).length+(starts k (columns s q P k H)).length

variable {s : State} {q : Bool} {r x y X : Int} {P k n i j b : Nat} {l : List Int}

variable {L H : Int} {T : Nat} {v : Point}

theorem Price.saturated {A B : Nat} (u : Price k A B l) (a : 0<k) :
    Full k l ↔ A=k := by
  constructor
  · intro m
    have d : ((List.range k).map fun i : Nat => (i:Int)).Nodup := by
      unfold List.Nodup
      rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp (fun t e => by omega)
    have b : (List.range k).map (fun i : Nat => (i:Int)) ⊆ l := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      have := List.mem_range.mp hi
      exact m _ (by omega) (by omega)
    have g := d.length_le_of_subset b
    rw [List.length_map,List.length_range,u.card] at g
    have := u.space
    omega
  · intro e
    have := u.space
    rcases u.zero.mp (by omega) with z|z
    · have t := u.card
      rw [z,List.length_nil] at t
      omega
    exact z

theorem Price.solid {A B : Nat} (u : Price k A B l) (a : 0<k)
    (m : Full k l) : 28*k≤3*B := by
  have v := u.extra
  rw [(u.saturated a).mp m,u.zero.mpr (.inr m)] at v
  omega

theorem lower (h : March s q P k) (hc : Clear s X)
    (e : ∀ i, i<P → r≤rank s q i) : Wall s q P k r r := by
  have g := residues s q P h.speed r
  have d := distinct h (h.floor e)
  have p := g.sum h.speed d
  have b := cyclic h hc e
  have a : (columns s q P k r).length=(phases s q P r 0).length := List.length_map _
  rw [a] at p b
  exact ⟨g,d,a,p,g.zero h.speed,(h.rate hc e).1,b⟩

theorem upper (h : March s q P k) (f : FiniteSupport s.board)
    (e : ∀ i, i<P → rank s q i≤r) : Wall s q P k r (r-3) := by
  obtain ⟨X,_,c⟩ := DiagonalStrip.fresh_east_cut (finiteSupport_rotate f (Grid.roll q))
  have m (i : Nat) (hi : i<P) : -r≤rank (rotateState (Grid.roll q) s) (!q) i := by
    rw [rank_turned]
    have := e i hi
    omega
  have p := lower h.turned (X:=X) c m
  unfold Wall at p
  rw [turn_phases,turn_phases,Int.sub_zero,turn_columns] at p
  have g := residues s q P h.speed r
  have u := original p.unique
  have a : (columns s q P k r).length=(phases s q P r 0).length := List.length_map _
  have t := p.extra
  rw [turn_starts g,List.length_map] at t
  have z := g.sum h.speed u
  rw [a] at z
  exact ⟨g,u,a,z,g.zero h.speed,p.base,t⟩

theorem combine (w : L+7≤H)
    (e : ∀ i, i<P → L≤rank s q i ∧ rank s q i≤H)
    (u : Wall s q P k L L) (v : Wall s q P k H (H-3)) :
    28*edges s q P L H + 3*center s q P L H ≤ 3*P+8*runs s q P k L H ∧
    edges s q P L H+runs s q P k L H≤2*k := by
  have a := Delta.partition w e
  unfold Wall at u v
  have g := u.extra
  have b := v.extra
  have z := u.space
  have t := v.space
  unfold edges runs
  omega

theorem physical (h : HighwayFrom s T P v) (f : FiniteSupport s.board)
    (p : 0<P) (a : 0<k) (x : v.1=(k:Int)) (d : v.1+sign q v.2=0)
    (e : ∀ i, i<P → L≤rank (run s T) q i ∧ rank (run s T) q i≤H) :
    Wall (run s T) q P k L L ∧ Wall (run s T) q P k H (H-3) ∧
    (L+7≤H →
      28*edges (run s T) q P L H + 3*center (run s T) q P L H ≤
        3*P+8*runs (run s T) q P k L H ∧
      edges (run s T) q P L H+runs (run s T) q P k L H ≤ 2*k) := by
  have m := onward h p a x d
  have t := finiteSupport_run s f T
  obtain ⟨X,_,c⟩ := DiagonalStrip.fresh_east_cut t
  have u := lower m (X:=X) c (r:=L) (fun i hi => (e i hi).1)
  have z := upper m t (r:=H) (fun i hi => (e i hi).2)
  exact ⟨u,z,fun w => combine w e u z⟩

end LangtonsAnt.Basin.Estuary
