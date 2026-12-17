import SignPriceDual

/-!
# A causal ledger with actual route witnesses

Each visited point stores a cheapest ticket known at the current
time. A ticket contains a start and the retained indices in reverse
order. Ties prefer the new proposal, so every free start records
its own empty route. The desk at index i has processed queries <i.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Price

open Bilateral Bilateral.Active

variable {s z : State} {P T a b i j m n t K : Nat} {xs : List Nat}
  {u : Nat → Nat} {p q : Point}

structure Ticket where
  root : Nat
  rev : List Nat

def Ticket.kept (r : Ticket) := r.rev.reverse
def Ticket.cost (r : Ticket) := r.kept.length

def stop (i : Nat) : Ticket := ⟨i,[]⟩
def Ticket.step (r : Ticket) (i : Nat) : Ticket := ⟨r.root,i::r.rev⟩

abbrev Desk := Point → Option Ticket

def best (r : Ticket) : Option Ticket → Ticket
  | none => r
  | some w => if r.cost≤w.cost then r else w

def put (d : Desk) (p : Point) (r : Ticket) : Desk :=
  fun q => if q=p then some (best r (d p)) else d q

def proposal (s : State) (b i : Nat) (d : Desk) : Ticket :=
  if i≤b then stop i else ((d (site s (i-1))).getD (stop (i-1))).step (i-1)

def book (s : State) (T b : Nat) : Nat → Desk
  | 0 => fun _ => none
  | i+1 =>
    let d := book s T b i
    if i<T then d else put d (site s i) (proposal s b i d)

def ticket (s : State) (T b i : Nat) :=
  ((book s T b (i+1)) (site s i)).getD (stop i)

def bill (s : State) (T b i : Nat) := (ticket s T b i).cost

variable {d : Desk} {r w : Ticket}

theorem Ticket.kept_step (r : Ticket) (i : Nat) : (r.step i).kept=r.kept++[i] := by
  simp [Ticket.kept,Ticket.step]

theorem Ticket.cost_step (r : Ticket) (i : Nat) : (r.step i).cost=r.cost+1 := by
  rw [Ticket.cost,Ticket.kept_step,List.length_append]
  rfl

theorem best_new (r : Ticket) (o : Option Ticket) : (best r o).cost≤r.cost := by
  cases o with
  | none => exact Nat.le_refl _
  | some w => rw [best];split <;> omega

theorem best_old (r w : Ticket) : (best r (some w)).cost≤w.cost := by
  rw [best];split <;> omega

theorem picked (r : Ticket) (o : Option Ticket) : best r o=r ∨ o=some (best r o) := by
  cases o with
  | none => exact .inl rfl
  | some w => rw [best];split <;> simp

theorem cheapest (i : Nat) (o : Option Ticket) : best (stop i) o=stop i := by
  cases o with
  | none => rfl
  | some w => rw [best,ite_eq_left (show (stop i).cost≤w.cost from Nat.zero_le _)]

theorem update (hi : T≤i) (s : State) (b : Nat) :
    book s T b (i+1)=put (book s T b i) (site s i) (proposal s b i (book s T b i)) := by
  rw [book];simp only [ite_eq_right (Nat.not_lt_of_ge hi)]

theorem posted (hi : T≤i) (s : State) (b : Nat) :
    book s T b (i+1) (site s i)=some (ticket s T b i) := by
  rw [ticket,update hi];simp [put]

theorem chosen (hi : T≤i) (s : State) (b : Nat) :
    ticket s T b i=best (proposal s b i (book s T b i)) (book s T b i (site s i)) := by
  rw [ticket,update hi];simp [put]

theorem boundary (hi : T≤i) (hb : i≤b) (s : State) : ticket s T b i=stop i := by
  rw [chosen hi,proposal,ite_eq_left hb,cheapest]

theorem advance (hb : b<i+1) (s : State) (T : Nat) :
    proposal s b (i+1) (book s T b (i+1))=(ticket s T b i).step i := by
  rw [proposal,ite_eq_right (Nat.not_le_of_lt hb),Nat.add_sub_cancel]
  rfl

end LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Price
