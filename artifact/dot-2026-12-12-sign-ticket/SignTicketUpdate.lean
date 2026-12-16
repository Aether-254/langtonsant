import SignTicketStep

/-!
# Updating the right endpoint

Only growth beyond max(A,t+1) is a record. When no ticket exists
at time t, moving the empty window start already forces an increase
from t to at least t+1.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket
open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active Bilateral.Active.Focus
open Pigment BlackCountBound.Lexicon

variable {s : State} {t i j k n A B C D P T M N R : Nat} {p : Point}

structure Record (s : State) (t j : Nat) : Prop extends Next s t j where
  white : readColor s t=false
  ahead : ∀ k, Due s t k → k<j

theorem At.le (h : At s t A) (g : At s (t+1) B) : A≤B := by
  have ht := g.lo
  apply h.bound.mpr
  refine ⟨by omega,?_⟩
  intro j hj
  by_cases he : t<j
  · exact g.upper _ (hj.keep (Nat.le_succ _) he)
  omega

theorem At.update (h : At s t A) (g : At s (t+1) B) :
    B≤C ↔ A≤C ∧ t+1≤C ∧ ∀ j, Next s t j → readColor s t=false → j<C := by
  constructor
  · intro he
    exact ⟨Nat.le_trans (h.le g) he,Nat.le_trans g.lo he,
      fun j hh hw => Nat.lt_of_lt_of_le (g.upper _ (created hh hw).1) he⟩
  rintro ⟨ha,hb,hh⟩
  apply g.bound.mpr
  refine ⟨hb,?_⟩
  intro j hj
  rcases step.mp hj with ⟨hm,_⟩|⟨hx,hw⟩
  · exact Nat.lt_of_lt_of_le (h.upper _ hm) ha
  exact hh j hx hw

theorem simple (h : At s t A) (g : At s (t+1) B)
    (hn : ∀ j, Next s t j → readColor s t≠false) : B=max A (t+1) := by
  have ht := g.lo
  have hu := h.le g
  exact Nat.le_antisymm ((h.update g).mpr
    ⟨by omega,by omega,fun j hj hw => (hn j hj hw).elim⟩) (by omega)

theorem on_black (h : At s t A) (g : At s (t+1) B)
    (hb : readColor s t=true) : B=A := by
  have hl := h.upper t (now.mpr hb)
  rw [simple h g (fun _ _ => by simp [hb])]
  omega

theorem no_return (h : At s t A) (g : At s (t+1) B)
    (hn : ¬∃ j, Next s t j) : B=max A (t+1) :=
  simple h g (fun j hj => (hn ⟨j,hj⟩).elim)

theorem on_white (h : At s t A) (g : At s (t+1) B)
    (hw : readColor s t=false) (hn : Next s t j) : B=max A (j+1) := by
  have hu := h.le g
  have ht := g.upper _ (created hn hw).1
  have ho := hn.order
  apply Nat.le_antisymm _ (by omega)
  apply (h.update g).mpr
  refine ⟨by omega,by omega,?_⟩
  intro k hk _
  rw [distinct hk hn]
  omega

theorem Record.start (r : Record s t j) (h : At s t A) : A≤j :=
  h.bound.mpr ⟨Nat.le_of_lt r.order,r.ahead⟩

theorem Record.finish (r : Record s t j) (h : At s t A) (g : At s (t+1) B) :
    B=j+1 := by
  rw [on_white h g r.white r.toNext]
  have := r.start h
  omega

theorem leap (h : At s t A) (g : At s (t+1) B) :
    max A (t+1)<B ↔ ∃ j, Record s t j := by
  constructor
  · intro he
    have hh := g.last (by omega)
    have hn : ¬Due s t (B-1) := fun hx => by have := h.upper _ hx;omega
    obtain ⟨hm,hw⟩ := new_iff.mp ⟨hh,hn⟩
    exact ⟨_,hm,hw,fun k hk => by have := h.upper _ hk;omega⟩
  rintro ⟨j,r⟩
  have := r.order
  have := r.start h
  rw [r.finish h g]
  omega

theorem rise (h : At s t A) (g : At s (t+1) B) :
    A<B ↔ A=t ∨ ∃ j, Record s t j := by
  rw [←leap h g]
  have ht := h.lo
  have hu := g.lo
  omega

theorem mono (hs : Supply s) (h : i≤j) : front hs i≤front hs j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih ((spec hs _).le (spec hs _))

end LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket
