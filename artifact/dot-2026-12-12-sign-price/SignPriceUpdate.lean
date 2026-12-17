import SignPriceReach

/-!
# Exact update at first occurrences and revisits

Prior visits are taken only from [T,i). A read before T is not a
free predecessor. Between consecutive queries to a site its ticket
does not change, and at the next query its cost cannot increase.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Price

open Bilateral Bilateral.Active

variable {s z : State} {P T a b i j m n t K : Nat} {xs : List Nat}
  {u : Nat → Nat} {p q : Point}

variable {d : Desk} {r w : Ticket}

theorem blank (s : State) (b : Nat) (hi : i≤T) : book s T b i p=none := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [book]
    simp only [ite_eq_left (by omega : i<T)]
    exact ih (by omega)

theorem unchanged (h : i≤j) (hf : ∀ k, i≤k → k<j → site s k≠p) (T b : Nat) :
    book s T b j p=book s T b i p := by
  induction j with
  | zero =>
    have he : i=0 := by omega
    rw [he]
  | succ j ih =>
    by_cases he : i=j+1
    · rw [he]
    have hk := hf j (by omega) (by omega)
    have hu := ih (by omega) (fun k hl ht => hf k hl (by omega))
    by_cases hv : T≤j
    · rw [update hv,put,ite_eq_right (Ne.symm hk),hu]
    rw [book];simp only [ite_eq_left (by omega : j<T)]
    exact hu

theorem previous (hi : T≤i) (h : Next s i j) (b : Nat) :
    book s T b j (site s j)=some (ticket s T b i) := by
  have he : site s i=site s j := h.same
  rw [←he,unchanged (p:=site s i) h.order (fun k hk hl => h.clear k hk hl),posted hi]

theorem untouched (hi : T≤i) (h : ∀ j, T≤j → j<i → site s j≠site s i) (b : Nat) :
    book s T b i (site s i)=none := by
  rw [unchanged hi h,blank s b (Nat.le_refl _)]

theorem revisited (hb : T≤b) (hj : b<j+1) (hi : T≤i) (h : Next s i (j+1)) :
    ticket s T b (j+1)=best ((ticket s T b j).step j) (some (ticket s T b i)) := by
  rw [chosen (by omega : T≤j+1),previous hi h,advance hj]

theorem first (hb : T≤b) (hj : b<j+1)
    (h : ∀ i, T≤i → i<j+1 → site s i≠site s (j+1)) :
    ticket s T b (j+1)=(ticket s T b j).step j := by
  have he : T≤j+1 := by omega
  rw [chosen he,untouched he h,advance hj,best]

theorem best_cost (r w : Ticket) : (best r (some w)).cost=min r.cost w.cost := by
  rw [best];split <;> omega

theorem next_bill (hb : T≤b) (hj : b<j+1) (hi : T≤i) (h : Next s i (j+1)) :
    bill s T b (j+1)=min (bill s T b j+1) (bill s T b i) := by
  rw [bill,revisited hb hj hi h,best_cost,Ticket.cost_step]
  rfl

theorem new_bill (hb : T≤b) (hj : b<j+1)
    (h : ∀ i, T≤i → i<j+1 → site s i≠site s (j+1)) :
    bill s T b (j+1)=bill s T b j+1 := by
  rw [bill,first hb hj h,Ticket.cost_step]
  rfl

theorem valid (s : State) (T b t : Nat) : Valid s T b t (bill s T b) := by
  apply local_iff.mpr
  refine ⟨?_,?_,?_⟩
  · intro i hi he
    rw [bill,boundary hi he]
    rfl
  · intro i hi _
    by_cases he : i+1≤b
    · rw [bill,boundary (by omega : T≤i+1) he];exact Nat.zero_le _
    rw [bill,chosen (by omega : T≤i+1),advance (by omega : b<i+1)]
    exact Nat.le_trans (best_new _ _) (Nat.le_of_eq (Ticket.cost_step _ _))
  intro i j hi _ hh
  rw [bill,chosen (Nat.le_trans hi (Nat.le_of_lt hh.order)),previous hi hh]
  exact best_old _ _

end LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Price
