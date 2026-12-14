import LoopTransfer

/-!
# Consecutive matched-pose returns with a common hot cloud

The return times partition a tail, not necessarily the whole orbit.
At step k we can require exact board agreement on every previously
requested finite list and on the first k+1 sites of the cloud.
-/

namespace LangtonsAnt.RangePower.Patch.Loop
open Occupation (count Frequent)
noncomputable section

structure Chain (s : State) (p : Point) (c L : Nat)
    (B : Nat → Nat) (K : Nat → List Point) (q : Nat → Point) (b : Nat → Nat) : Prop where
  rooted : Rooted p q
  grows : ∀ k, b k < b (k+1)
  back : ∀ k, (run s (b k)).pos = p
  pose : ∀ k, (run s (b k)).dir = (run s (b (k+1))).dir
  quota : ∀ k, c*(b (k+1)-b k) ≤ L * count s (b k) (b (k+1)-b k) p
  active : ∀ k, ∀ i ≤ k, B k < count s (b k) (b (k+1)-b k) (q i)
  compare : ∀ k, ∀ i ≤ k, count s (b k) (b (k+1)-b k) p ≤
    toll i * count s (b k) (b (k+1)-b k) (q i)
  stable : ∀ k, ∀ i ≤ k, ∀ z ∈ q i :: K i,
    (run s (b k)).board z = (run s (b (k+1))).board z

variable {s : State} {p : Point} {c L : Nat} {B b : Nat → Nat}
  {K : Nat → List Point} {q : Nat → Point}

private def score (s : State) (p : Point) (c L : Nat) (q : Nat → Point)
    (N : Nat → Nat) : Nat → Nat → Nat
  | 0, j => L*(visits s (N j) p+1) - c*N j
  | i+1, j => toll i * visits s (N j) (q i) - visits s (N j) p

theorem Screen.chain {F : Nat → Prop} (h : Screen s p c L F) (B : Nat → Nat) (K : Nat → List Point) :
    ∃ (q : Nat → Point) (b : Nat → Nat), (∀ k, F (b k)) ∧ Chain s p c L B K q b := by
  obtain ⟨q,N,hq,hF,hn,hv,hp⟩ := h.order
  let R (k : Nat) := toll k * B (k-2) + k
  obtain ⟨a,ha,ha',hh,hd⟩ := snapshots (score s p c L q N) (fun j => run s (N j))
    (fun i => q i :: K i) R
  let b (k : Nat) := N (a (k+1))
  have hl (k : Nat) : k ≤ a k := Nat.le_trans (Nat.le_add_left _ _) (ha k)
  have hb (k : Nat) : b k < b (k+1) ∧
      toll (k+2) * B k < count s (b k) (b (k+1)-b k) p := by
    apply count_gap hn hv
    have he := ha' (k+1)
    change a (k+1) + toll (k+2) * B k < a (k+2)
    unfold R at he
    rw [show k+1+1-2=k by omega,show k+1+1=k+2 by omega] at he
    omega
  have hc (k i : Nat) (hi : i ≤ k) : count s (b k) (b (k+1)-b k) p ≤
      toll i * count s (b k) (b (k+1)-b k) (q i) :=
    comparison (Nat.le_of_lt (hb k).1)
      ((hp (a (k+1+1))).2.2 i (Nat.le_trans (by omega : i≤k+1+1) (hl _)))
      (hd (k+1) (i+1) (by omega)).1
  refine ⟨q,b,fun k => hF (a (k+1)),hq,fun k => (hb k).1,fun k => (hp _).1,fun k => hh (k+1),?_,?_,hc,?_⟩
  · intro k
    exact budget (Nat.le_of_lt (hb k).1) (hp _).2.1 (hd (k+1) 0 (Nat.zero_le _)).1
  · intro k i hi
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le (hb k).2
      (Nat.le_trans (hc k i hi) (Nat.mul_le_mul_right _ (toll_mono (by omega)))))
  · exact fun k i hi => (hd (k+1) i (by omega)).2

theorem Rich.chain (h : Rich s p c L) (B : Nat → Nat) (K : Nat → List Point) :
    ∃ q b, Chain s p c L B K q b := by
  obtain ⟨q,b,_,hx⟩ := h.screen.chain B K
  exact ⟨q,b,hx⟩

theorem recurrent (h : Recurrent (fun t => (run s t).pos) p)
    (B : Nat → Nat) (K : Nat → List Point) : ∃ q b, Chain s p 0 0 B K q b :=
  (rich_recurrent h).chain B K

theorem frequent (h : Frequent (fun T _ => T=0) s p L)
    (B : Nat → Nat) (K : Nat → List Point) : ∃ q b, Chain s p 1 L B K q b :=
  (rich_frequent h).chain B K

theorem Chain.same_heading (h : Chain s p c L B K q b) (k : Nat) :
    (run s (b k)).dir = (run s (b 0)).dir := by
  induction k with
  | zero => rfl
  | succ k ih => exact (h.pose k).symm.trans ih

theorem Chain.long (h : Chain s p c L B K q b) (k : Nat) : b k + B k < b (k+1) := by
  have he := Nat.lt_of_lt_of_le (h.active k 0 (Nat.zero_le _))
    (visits_le_length (run s (b k)) (b (k+1)-b k) (q 0))
  omega

theorem Chain.recurrent (h : Chain s p c L B K q b) (i : Nat) :
    Recurrent (fun t => (run s t).pos) (q i) := by
  intro M
  let k := M+i
  have hb : k ≤ b k := by have := clocks h.grows (Nat.zero_le k);omega
  have hv : 0 < count s (b k) (b (k+1)-b k) (q i) :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) (h.active k i (by unfold k;omega))
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hv)
  refine ⟨b k + j,by unfold k at hb ⊢;omega,?_⟩
  dsimp only
  rw [run_add]
  exact (DiagonalStrip.mem_visitTimes.mp hj).2

end
end LangtonsAnt.RangePower.Patch.Loop
