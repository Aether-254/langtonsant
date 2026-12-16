import SignTraceLanguage

/-!
# Tickets of first future use

At cut t, every active black site p has exactly one ticket due at its
first query j≥t, including j=t. Due times are absolute, not delays.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket
open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active Bilateral.Active.Focus
open Pigment BlackCountBound.Lexicon

variable {s : State} {t i j k n A B C D P T M N R : Nat} {p : Point}

structure Due (s : State) (t j : Nat) : Prop where
  order : t≤j
  black : readColor s j=true
  clear : ∀ k, t≤k → k<j → (run s k).pos≠(run s j).pos

theorem now : Due s t t ↔ readColor s t=true :=
  ⟨Due.black,fun hb => ⟨Nat.le_refl _,hb,by intro k hk hl;omega⟩⟩

theorem Due.ink (h : Due s t j) : (run s t).board (run s j).pos=true := by
  rw [←hold h.order h.clear]
  exact h.black

theorem Due.used (h : Due s t j) : Used (run s t) (run s j).pos :=
  ⟨⟨j-t,by rw [←run_add,Nat.add_sub_cancel' h.order]⟩,h.ink⟩

theorem due (h : Used (run s t) p) : ∃ j, Due s t j ∧ (run s j).pos=p := by
  obtain ⟨j,hj,rfl,he⟩ := Bridge.later h.1
  exact ⟨j,⟨hj,(hold hj he).trans h.2,he⟩,rfl⟩

theorem Due.unique (h : Due s t i) (g : Due s t j)
    (he : (run s i).pos=(run s j).pos) : i=j := by
  by_cases hl : i<j
  · exact (g.clear _ h.order hl he).elim
  by_cases hr : j<i
  · exact (h.clear _ g.order hr he.symm).elim
  omega

theorem offset :
    Due s t (t+k) ↔ Ledger.First (run s t) k ∧ readColor (run s t) k=true := by
  rw [readColor,←run_add]
  constructor
  · intro h
    exact ⟨fun i hi => by
      rw [←run_add,←run_add]
      exact h.clear _ (by omega) (by omega),h.black⟩
  rintro ⟨hf,hb⟩
  refine ⟨by omega,hb,?_⟩
  intro i hi hl
  have he := hf (i-t) (by omega)
  rwa [←run_add,←run_add,Nat.add_sub_cancel' hi] at he

theorem soon_iff : Soon (run s t) N ↔ ∀ j, Due s t j → j<t+N := by
  constructor
  · intro h j hj
    obtain ⟨i,hi,he⟩ := visit_iff.mp (h _ hj.used)
    rw [←run_add] at he
    exact Nat.lt_of_not_ge fun hl => hj.clear _ (by omega) (by omega) he
  intro h p hp
  obtain ⟨j,hj,rfl⟩ := due hp
  have hl := h _ hj
  have ho := hj.order
  exact visit_iff.mpr ⟨j-t,by omega,by rw [←run_add,Nat.add_sub_cancel' hj.order]⟩

end LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket
