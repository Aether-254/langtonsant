import SignTicketRecord

/-!
# First-use endpoint dichotomy

The relative horizon is uniformly bounded on a translating orbit.
Conversely, any failure of divergence gives translation under Supply.
For nonmotion, lengths of *all* sufficiently late records exceed any
fixed bound and such records occur cofinally.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket
open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active Bilateral.Active.Focus
open Pigment BlackCountBound.Lexicon

variable {s : State} {t i j k n A B C D P T M N R : Nat} {p : Point}

theorem dichotomy (hs : Supply s) :
    Moves s ↔ ∃ M, ∀ n, front hs n≤n+M := by
  refine ⟨bounded hs,?_⟩
  rintro ⟨M,hm⟩
  apply Classical.byContradiction
  intro hn
  obtain ⟨V,hv⟩ := (growth hs).mpr hn M
  exact Nat.not_le_of_lt (hv V (Nat.le_refl _)) (hm V)

theorem long (hs : Supply s) (hm : ¬Moves s) (M : Nat) :
    ∃ V, ∀ i j, V≤i → Record s i j → i+M<j := by
  obtain ⟨V,hv⟩ := (growth hs).mpr hm M
  exact ⟨V,fun i _ hi hr => Nat.lt_of_lt_of_le (hv i hi) (hr.start (spec hs i))⟩

theorem old_ink (r : Record s i j) (hi : i<t) (hj : t≤j) :
    Due s t j := (created r.toNext r.white).1.keep hi hj

theorem Record.clock (r : Record s i j) :
    readColor s i=false ∧ readColor s j=true ∧ (j-i)%4=0 ∧ 4≤j-i := by
  have ho := r.order
  have he := Wall.clock r.same
  exact ⟨r.white,(old_ink r ho (Nat.le_refl _)).black,by omega⟩

theorem finite (hf : FiniteSupport s.board) :
    (¬Moves s ↔ Diverges (Supply.of_finite hf)) ∧
    (¬Moves s ↔ ∀ B, ∃ i j, B≤i ∧ i+B<j ∧ Record s i j) :=
  ⟨(growth _).symm,records (Supply.of_finite hf)⟩

end LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket
