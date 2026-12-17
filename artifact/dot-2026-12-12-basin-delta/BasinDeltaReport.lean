import BasinDeltaWalls

/-!
# Cost of wall visits in one period

If the two four-rank neighborhoods do not overlap, the price
of both exposed edges can be summed, reserving every intervening
phase. Neither the period nor the displacement must be primitive.
-/
namespace LangtonsAnt.Basin.Delta
open Grid Gulf Pier Jetty Buoy Quay Marina

def edges (s : State) (q : Bool) (P : Nat) (L H : Int) :=
  (phases s q P L 0).length + (phases s q P H 0).length

def center (s : State) (q : Bool) (P : Nat) (L H : Int) :=
  (phases s q P (L+4) (H-L-8)).length

variable {s : State} {q : Bool} {r d X A B : Int} {P k n i b : Nat}

variable {L H : Int} {T : Nat} {v : Point}

theorem partition (w : L+7≤H) (e : ∀ i, i<P → L≤rank s q i ∧ rank s q i≤H) :
    (phases s q P L 3).length + center s q P L H + (phases s q P (H-3) 3).length = P := by
  let f := fun (x d : Int) (i : Nat) => decide (x≤rank s q i ∧ rank s q i≤x+d)
  have aux (l : List Nat) (u : ∀ i, i∈l → i<P) :
      (l.filter (f L 3)).length + (l.filter (f (L+4) (H-L-8))).length +
        (l.filter (f (H-3) 3)).length = l.length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      have h := e a (u _ List.mem_cons_self)
      have v := ih (fun i p => u _ (List.mem_cons_of_mem a p))
      dsimp only [f] at v ⊢
      simp only [List.filter_cons,List.length_cons,decide_eq_true_eq]
      split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega
  have := aux (List.range P) (fun _ p => List.mem_range.mp p)
  rw [List.length_range] at this
  exact this

theorem March.combined (h : March s q P k) (f : FiniteSupport s.board)
    (w : L+7≤H) (e : ∀ i, i<P → L≤rank s q i ∧ rank s q i≤H) :
    8*edges s q P L H + center s q P L H ≤ P ∧
    36*edges s q P L H + 3*center s q P L H ≤ 3*P+16*k := by
  have a := h.lower f (r:=L) (fun i t => (e i t).1)
  have b := h.upper f (r:=H) (fun i t => (e i t).2)
  have := partition w e
  unfold edges
  omega

theorem physical (h : HighwayFrom s T P v) (f : FiniteSupport s.board)
    (p : 0<P) (a : 0<k) (x : v.1=(k:Int)) (d : v.1+sign q v.2=0)
    (w : L+7≤H) (e : ∀ i, i<P → L≤rank (run s T) q i ∧ rank (run s T) q i≤H) :
    8*edges (run s T) q P L H + center (run s T) q P L H ≤ P ∧
    36*edges (run s T) q P L H + 3*center (run s T) q P L H ≤ 3*P+16*k :=
  (onward h p a x d).combined (finiteSupport_run s f T) w e

end LangtonsAnt.Basin.Delta
