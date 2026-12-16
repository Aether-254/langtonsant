import SignTraceTicket

/-!
# Successive records overlap

Adjacent records are consecutive in the order of their left endpoints.
Each record is itself a pair of consecutive visits to one site; the
intervening timesteps may query many other sites.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket.Crossing
open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active Bilateral.Active.Focus
open Onset.Cost

variable {s : State} {i j k l n a b T U V P M R L : Nat} {x y : Point}

structure Adjacent (s : State) (i j k l : Nat) : Prop where
  first : Record s i j
  second : Record s k l
  order : i<k
  clear : ∀ a b, i<a → a<k → ¬Record s a b

theorem Adjacent.unique (h : Adjacent s i j k l) (g : Adjacent s i j a b) :
    k=a ∧ l=b := by
  by_cases ht : k<a
  · exact (g.clear _ _ h.order ht h.second).elim
  by_cases ha : a<k
  · exact (h.clear _ _ g.order ha g.second).elim
  obtain rfl : k=a := by omega
  exact ⟨rfl,Ticket.distinct h.second.toNext g.second.toNext⟩

theorem increase (hs : Supply s) (h : Record s i j) (g : Record s k l) (hi : i<k) :
    j<l := by
  have he := h.finish (spec hs _) (spec hs _)
  have hf := g.start (spec hs _)
  have hg := mono hs (show i+1≤k from hi)
  omega

theorem Adjacent.ends (h : Adjacent s i j k l) (hs : Supply s) : j<l :=
  increase hs h.first h.second h.order

theorem adjacent (hs : Supply s) (h : Record s i j) (g : Record s k l)
    (hl : i<k) (he : front hs k=front hs (i+1)) : Adjacent s i j k l := by
  refine ⟨h,g,hl,?_⟩
  intro a b ha hb hh
  have hx := mono hs (show i+1≤a from ha)
  have hy := mono hs (show a+1≤k from hb)
  have hz := (leap (spec hs a) (spec hs _)).mpr ⟨b,hh⟩
  omega

theorem successor (hs : Supply s) (hm : ¬Moves s) (M : Nat) :
    ∃ V, ∀ i j, V≤i → Record s i j →
      ∃ k l, Adjacent s i j k l ∧ k+M<j := by
  obtain ⟨V,hv⟩ := next_up ((growth hs).mpr hm) M
  refine ⟨V,?_⟩
  intro i j hi hr
  obtain ⟨k,l,hk,he,ht,hq⟩ := hv (i+1) (by omega)
  have hf := hr.finish (spec hs _) (spec hs _)
  exact ⟨_,_,adjacent hs hr hq hk he,by omega⟩

theorem overlap (hs : Supply s) (hm : ¬Moves s) (M : Nat) :
    ∃ V, ∀ i j k l, V≤i → Adjacent s i j k l → k+M<j := by
  obtain ⟨V,hv⟩ := successor hs hm M
  refine ⟨V,?_⟩
  intro i j k l hi hh
  obtain ⟨a,b,ha,ht⟩ := hv i j hi hh.first
  rwa [(hh.unique ha).1]

theorem separate (h : Adjacent s i j k l) (hk : k<j) :
    (run s i).pos≠(run s k).pos :=
  Ne.symm (h.first.clear _ h.order hk)

end LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket.Crossing
