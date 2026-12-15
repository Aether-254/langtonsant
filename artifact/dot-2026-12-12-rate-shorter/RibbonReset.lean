import RibbonRoutes

/-!
# Historical record matching from two aligned arrivals

For any positive translating period P, a horizontal excursion cannot
go back more than ⌈P/4⌉ relative to a starting point if the x drift
is nonnegative: count the horizontal moves in the two parts of the
period, then translate. A record at the same phase in a later block
pins down the sign. A wide enough interval at the first contact now
prevents any interference from its old opposite boundary.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
open Entry
variable {s : State} {T P t k : Nat} {a b : Int} {v : Point}

theorem jump (h : HighwayFrom s T P v) (ht : T≤t) (k : Nat) :
    (run s (t+P*k)).pos.1=(run s t).pos.1+(k:Int)*v.1 ∧
    (run s (t+P*k)).dir=(run s t).dir := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,Int.natCast_succ,Int.add_mul,Int.one_mul]
    have hx := congrArg Prod.fst (h (t+P*k) (by omega)).1
    change (run s (t+P*k+P)).pos.1=(run s (t+P*k)).pos.1+v.1 at hx
    rw [hx,(h (t+P*k) (by omega)).2,ih.1,ih.2,Int.add_assoc]
    exact ⟨rfl,rfl⟩

theorem setback (h : HighwayFrom s T P v) (hp : 0<P) (hv : 0≤v.1) (ht : T≤t) (n : Nat) :
    (run s t).pos.1-((P+3)/4 : Nat)≤(run s (t+n)).pos.1 := by
  let r := n%P
  have hr : r<P := Nat.mod_lt _ hp
  have hx := Entry.travel (rotateState .south (run s t)) r
  rw [rotate_run,←run_add] at hx
  change -(run s (t+r)).pos.1≤ -(run s t).pos.1+_ at hx
  have hy := Entry.travel (run s (t+r)) (P-r)
  rw [←run_add,show t+r+(P-r)=t+P by omega,(h t ht).1] at hy
  have ha : (run s t).pos.1-((P+3)/4 : Nat)≤(run s (t+r)).pos.1 := by dsimp at hy;omega
  have hm := Int.mul_nonneg (Int.natCast_nonneg (n/P)) hv
  have hq := (jump h (t:=t+r) (by omega) (n/P)).1
  rw [Nat.add_assoc,show r+P*(n/P)=n from Nat.mod_add_div n P] at hq
  omega

private theorem reset (h : eastEnd s b t<(run s (t+1)).pos.1) :
    eastEnd s b (t+1)=(run s (t+1)).pos.1 := by
  unfold eastEnd at *
  rw [edge]
  omega

theorem leader_jump (h : HighwayFrom s T P v) (ht : T≤t+1)
    (he : eastEnd s b t<(run s (t+1)).pos.1)
    (hl : newColumn s a b (t+P*k)=true) :
    eastEnd s b (t+1+P*k)=(run s (t+1+P*k)).pos.1 := by
  have hd := (jump h ht k).2.trans (advance_east he).2
  rw [show t+1+P*k=t+P*k+1 by omega] at hd ⊢
  apply reset
  rw [newColumn,decide_eq_true_eq] at hl
  have hm : (run s (t+P*k+1)).pos=move (run s (t+P*k)).pos (run s (t+P*k+1)).dir := rfl
  rw [hd] at hm
  rw [hm] at hl ⊢
  have := head s a b (t+P*k)
  simp only [move] at hl ⊢
  omega

theorem edge_jump (h : HighwayFrom s T P v) (ht : T≤t+1)
    (he : eastEnd s b t<(run s (t+1)).pos.1)
    (hl : newColumn s a b (t+P*k)=true) (n : Nat) :
    eastEnd s b (t+1+n+P*k)=eastEnd s b (t+1+n)+(k:Int)*v.1 := by
  induction n with
  | zero => rw [Nat.add_zero,leader_jump h ht he hl,reset he,(jump h ht k).1]
  | succ n ih =>
    have hh := (jump h (t:=t+1+n+1) (by omega) k).1
    rw [show t+1+n+1+P*k=t+1+n+P*k+1 by omega] at hh
    rw [←Nat.add_assoc (t+1) n 1,show t+1+n+1+P*k=t+1+n+P*k+1 by omega]
    have step' (i : Nat) : eastEnd s b (i+1)=max (eastEnd s b i) (run s (i+1)).pos.1 := rfl
    rw [step' (t+1+n+P*k),step' (t+1+n)]
    omega

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.jump
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.setback
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.leader_jump
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.edge_jump
