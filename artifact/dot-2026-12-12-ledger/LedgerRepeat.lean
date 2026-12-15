import LedgerScale

/-!
# A late first query repeats as a first query forever

If t from the first block coincides with k+P, write k=qP+r.
Compare r and t along the block in both cyclic directions. When
r≤t the two legs must cover at least (q+1)L and qL; when t<r
they cost at least (q+1)L and (q+2)L. Both force an early k.
-/
namespace LangtonsAnt.Pigment.Ledger
set_option maxHeartbeats 0
variable {s : State} {P r t k q : Nat} {v : Point}

def First (s : State) (k : Nat) := ∀ t<k, (run s t).pos≠(run s k).pos

theorem early (h : HighwayFrom s 0 P v) (u : r<P) (w : t<P)
    (eq : (run s t).pos=(run s (r+q*P+P)).pos) :
    r+q*P<cutoff P (stride v) := by
  obtain ⟨a,b⟩ := stride_bounds h (by omega)
  have e : rise s v t=rise s v r+↑(q*stride v)+stride v := by
    rw [←rise_mul h,←rise_period h]
    unfold rise;rw [eq]
  apply (exact_scale a b).bound u
  by_cases l : r≤t
  · have x := rise_gap s v l
    have y := rise_gap s v (by omega : t≤r+P)
    rw [rise_period h] at y
    left
    constructor <;> omega
  have x := rise_gap s v (by omega : t≤r)
  have y := rise_gap s v (by omega : r≤t+P)
  rw [rise_period h] at y
  right
  omega

theorem disjoint (h : HighwayFrom s 0 P v) (l : cutoff P (stride v)≤k) (w : t<P) :
    (run s t).pos≠(run s (k+P)).pos := by
  have rem := Nat.mod_lt k (by omega : 0<P)
  have div := Nat.mod_add_div k P
  rw [Nat.mul_comm P] at div
  intro e
  have z := early (q:=k/P) h rem w (by rw [div];exact e)
  omega

theorem First.next (a : First s k) (h : HighwayFrom s 0 P v)
    (l : cutoff P (stride v)≤k) : First s (k+P) := by
  intro t w e
  by_cases u : t<P
  · exact disjoint h l u e
  apply a (t-P) (by omega)
  have x := (h (t-P) (Nat.zero_le _)).1
  rw [Nat.sub_add_cancel (by omega : P≤t),e,(h k (Nat.zero_le _)).1,Prod.mk.injEq] at x
  apply Prod.ext <;> omega

theorem First.always (a : First s k) (h : HighwayFrom s 0 P v)
    (l : cutoff P (stride v)≤k) (q : Nat) :
    First s (k+q*P) ∧ readColor s (k+q*P)=readColor s k := by
  induction q with
  | zero => simpa using a
  | succ q ih =>
    rw [Nat.succ_mul,←Nat.add_assoc]
    exact ⟨ih.1.next h (by omega),(h.reads_periodic (Nat.zero_le _)).trans ih.2⟩

#print axioms disjoint
#print axioms First.next
#print axioms First.always
end LangtonsAnt.Pigment.Ledger
