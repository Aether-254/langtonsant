import SignPriceEqual

/-!
# Causality and transport of the actual optimizing ticket

Only equality of observed sites, not their coordinates or colors, is
needed. The entire selected ticket moves by the same time offset d.
The comparison uses no sites before T or after the queried time.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Price

open Bilateral Bilateral.Active

variable {s z : State} {P T a b i j m n t K : Nat} {xs : List Nat}
  {u : Nat → Nat} {p q : Point}

variable {d : Nat}

def Ticket.shift (r : Ticket) (d : Nat) : Ticket :=
  ⟨r.root+d,r.rev.map (· + d)⟩

theorem Ticket.shift_kept (r : Ticket) (d : Nat) :
    (r.shift d).kept=r.kept.map (· + d) := by
  simp [Ticket.shift,Ticket.kept,List.map_reverse]

theorem Ticket.shift_cost (r : Ticket) (d : Nat) : (r.shift d).cost=r.cost := by
  rw [Ticket.cost,Ticket.shift_kept,List.length_map];rfl

theorem Ticket.shift_step (r : Ticket) (i d : Nat) :
    (r.step i).shift d=(r.shift d).step (i+d) := rfl

theorem Ticket.shift_best (r w : Ticket) (d : Nat) :
    (best r (some w)).shift d=best (r.shift d) (some (w.shift d)) := by
  rw [best,best,Ticket.shift_cost,Ticket.shift_cost]
  split <;> rfl

theorem Ticket.shift_zero (r : Ticket) : r.shift 0=r := by
  simp [Ticket.shift]

def Pattern (s z : State) (T t d : Nat) :=
  ∀ i j, T≤i → i≤j → j≤t →
    (site s i=site s j ↔ site z (i+d)=site z (j+d))

theorem Pattern.next (h : Pattern s z T t d) (hi : T≤i) (hj : j≤t) (he : Next s i j) :
    Next z (i+d) (j+d) := by
  have ho := he.order
  refine ⟨by omega,(h i j hi (by omega) hj).mp he.same,?_⟩
  intro m hm hn hh
  have eq : site z (i+d)=site z ((m-d)+d) := by
    rw [Nat.sub_add_cancel (by omega : d≤m)]
    exact hh.symm
  exact he.clear (m-d) (by omega) (by omega)
    ((h i (m-d) hi (by omega) (by omega)).mpr eq).symm

theorem Pattern.ticket_eq (h : Pattern s z T t d) (hb : T≤b) (hi : T≤i) (ht : i≤t) :
    (ticket s T b i).shift d=ticket z (T+d) (b+d) (i+d) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases he : i≤b
    · rw [boundary hi he,boundary (by omega : T+d≤i+d) (by omega : i+d≤b+d)]
      rfl
    cases i with
    | zero => omega
    | succ i =>
      have hu := ih i (by omega) (by omega) (by omega)
      have hv : T+d≤b+d := by omega
      have hw : b+d<i+d+1 := by omega
      rw [show i.succ+d=i+d+1 by omega]
      by_cases hc : ∃ k, T≤k ∧ k<i+1 ∧ site s k=site s (i+1)
      · obtain ⟨k,hk,hk',hq,hr⟩ := Bridge.earlier (s:=s) (p:=site s (i+1)) hc
        have hn : Next s k (i+1) := ⟨hk',hq,fun m hm hm' hx => hr m hm hm' (hx.trans hq)⟩
        have hm := h.next hk ht hn
        rw [show i+1+d=i+d+1 by omega] at hm
        rw [revisited hb (by omega) hk hn,revisited hv hw (by omega) hm,
          Ticket.shift_best,Ticket.shift_step,hu,ih k hk' hk (by omega)]
      have hx : ∀ k, T≤k → k<i+1 → site s k≠site s (i+1) :=
        fun k hk hl he => hc ⟨k,hk,hl,he⟩
      have hy : ∀ k, T+d≤k → k<i+d+1 → site z k≠site z (i+d+1) := by
        intro k hk hl hs
        apply hx (k-d) (by omega) (by omega)
        apply (h _ _ (by omega) (by omega) ht).mpr
        rwa [Nat.sub_add_cancel (by omega : d≤k),show i+1+d=i+d+1 by omega]
      rw [first hb (by omega) hx,first hv hw hy,Ticket.shift_step,hu]

theorem Pattern.bill_eq (h : Pattern s z T t d) (hb : T≤b) (hi : T≤i) (ht : i≤t) :
    bill s T b i=bill z (T+d) (b+d) (i+d) := by
  rw [bill,bill,←h.ticket_eq hb hi ht,Ticket.shift_cost]

theorem causal (hb : T≤b) (ht : T≤t) (h : Pattern s z T t 0) :
    ticket s T b t=ticket z T b t := by
  simpa [Ticket.shift_zero] using h.ticket_eq hb ht (Nat.le_refl _)

end LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Price
