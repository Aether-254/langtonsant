import BasinDamReport

/-!
# Contacts on a periodic exposed edge

Only the x coordinate needs the positive k shift. The rank is x+y
(q=false) or x-y (q=true). No reflection is applied to the board.
A lower bound on the first P ranks extends to the entire trajectory.
-/
namespace LangtonsAnt.Basin.Delta
open Grid Gulf Pier Jetty Buoy Quay Marina

structure March (s : State) (q : Bool) (P k : Nat) : Prop where
  length : 0<P
  speed : 0<k
  step : ∀ i, (run s (P+i)).pos.1=(run s i).pos.1+k ∧ rank s q (P+i)=rank s q i

def phases (s : State) (q : Bool) (P : Nat) (r d : Int) : List Nat :=
  (List.range P).filter fun i => decide (r≤rank s q i ∧ rank s q i≤r+d)

variable {s : State} {q : Bool} {r d X A B : Int} {P k n i b : Nat}

theorem mem : i∈phases s q P r d ↔ i<P ∧ r≤rank s q i ∧ rank s q i≤r+d := by
  simp only [phases,List.mem_filter,List.mem_range,decide_eq_true_eq]

theorem low : i∈phases s q P r 0 ↔ i<P ∧ rank s q i=r := by
  rw [mem]
  omega

theorem March.shift (h : March s q P k) (b i : Nat) :
    (run s (b*P+i)).pos.1=(run s i).pos.1+↑(b*k) ∧ rank s q (b*P+i)=rank s q i := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul,Nat.succ_mul b k,Nat.add_comm (b*P) P,Nat.add_assoc]
    have := h.step (b*P+i)
    omega

theorem split (i : Nat) (p : 0<P) : ∃ j a, i=j*P+a ∧ a<P := by
  exact ⟨i/P,i%P,by rw [Nat.mul_comm,Nat.div_add_mod],Nat.mod_lt i p⟩

theorem March.floor (h : March s q P k) (e : ∀ i, i<P → r≤rank s q i) :
    ∀ i, r≤rank s q i := by
  intro i
  obtain ⟨j,a,rfl,ha⟩ := split i h.length
  rw [(h.shift j a).2]
  exact e a ha

theorem March.copies (h : March s q P k) (r d : Int) (n : Nat) :
    (phases s q (n*P) r d).length = n*(phases s q P r d).length := by
  induction n with
  | zero => simp [phases]
  | succ n ih =>
    have e : (fun i : Nat => decide (r≤rank s q (P+i) ∧ rank s q (P+i)≤r+d))
        = (fun i : Nat => decide (r≤rank s q i ∧ rank s q i≤r+d)) := by
      funext i
      rw [(h.step i).2]
    rw [Nat.succ_mul,Nat.add_comm (n*P) P,Nat.succ_mul]
    unfold phases at *
    rw [List.range_add,List.filter_append,List.length_append,List.filter_map,List.length_map]
    simp only [Function.comp_def,e,ih,Nat.add_comm]

theorem distance (s : State) (i : Nat) :
    s.pos.1-i ≤ (run s i).pos.1 ∧ (run s i).pos.1 ≤ s.pos.1+i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := Jetty.next s false i
    unfold Next at this
    omega

theorem March.limits (h : March s q P k) (b : Nat) (hi : i<P) :
    s.pos.1-P+↑(b*k) ≤ (run s (b*P+i)).pos.1 ∧
    (run s (b*P+i)).pos.1 ≤ s.pos.1+P+↑(b*k) := by
  rw [(h.shift b i).1]
  have := distance s i
  omega

end LangtonsAnt.Basin.Delta
