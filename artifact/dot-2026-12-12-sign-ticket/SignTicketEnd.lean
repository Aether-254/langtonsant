import SignTicketDue

/-!
# The absolute end of the first-use window

A=t for the empty set of tickets; otherwise A is one past its largest
due time. Unlike a last-contact deadline, A exists without assuming
that individual sites are eventually left forever.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket
open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active Bilateral.Active.Focus
open Pigment BlackCountBound.Lexicon

variable {s : State} {t i j k n A B C D P T M N R : Nat} {p : Point}

structure At (s : State) (t A : Nat) : Prop where
  lo : t≤A
  upper : ∀ j, Due s t j → j<A
  last : t<A → Due s t (A-1)

theorem At.bound (h : At s t A) : A≤B ↔ t≤B ∧ ∀ j, Due s t j → j<B := by
  constructor
  · exact fun he => ⟨Nat.le_trans h.lo he,fun _ hh => Nat.lt_of_lt_of_le (h.upper _ hh) he⟩
  rintro ⟨ht,hb⟩
  exact Nat.le_of_not_gt fun he => by have := hb _ (h.last (by omega));omega

theorem At.empty (h : At s t A) : A=t ↔ ∀ j, ¬Due s t j := by
  constructor
  · intro he j hj
    have := hj.order
    have := h.upper _ hj
    omega
  exact fun hh => Nat.le_antisymm (h.bound.mpr ⟨Nat.le_refl _,fun j hj => (hh j hj).elim⟩) h.lo

theorem At.unique (h : At s t A) (g : At s t B) : A=B :=
  Nat.le_antisymm (h.bound.mpr ⟨g.lo,g.upper⟩) (g.bound.mpr ⟨h.lo,h.upper⟩)

theorem At.horizon (h : At s t A) : Soon (run s t) N ↔ A≤t+N := by
  rw [soon_iff,h.bound,and_iff_right (Nat.le_add_right _ _)]

theorem At.least (h : At s t A) : Soon (run s t) N ↔ A-t≤N := by
  rw [h.horizon]
  omega

theorem At.slice (h : At s t A) : Language.Slice (run s t) N M ↔ N<A-t ∧ A-t≤M := by
  rw [Language.Slice,h.least,h.least]
  omega

theorem exists_at (hs : Supply s) (t : Nat) : ∃ A, At s t A := by
  obtain ⟨N,hd⟩ := deadline (hs.later t)
  obtain ⟨A,⟨hl,hu⟩,hm⟩ := exists_first_nat
    (fun B => t≤B ∧ ∀ j, Due s t j → j<B)
    ⟨t+N,Nat.le_add_right _ _,soon_iff.mp hd⟩
  refine ⟨A,hl,hu,?_⟩
  intro ht
  apply Classical.byContradiction
  intro he
  apply hm (A-1) (by omega)
  refine ⟨by omega,?_⟩
  intro j hj
  have hh := hu _ hj
  exact Nat.lt_of_not_ge fun hx => he (by rwa [←show j=A-1 by omega])

theorem at_iff : (∃ A, At s t A) ↔ Supply s := by
  constructor
  · rintro ⟨A,h⟩
    exact (supplied ((h.least.mpr (Nat.le_refl _)).tight)).earlier
  exact fun hs => exists_at hs t

noncomputable def front (hs : Supply s) (t : Nat) := Classical.choose (exists_at hs t)

theorem spec (hs : Supply s) (t : Nat) : At s t (front hs t) :=
  Classical.choose_spec (exists_at hs t)

end LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket
