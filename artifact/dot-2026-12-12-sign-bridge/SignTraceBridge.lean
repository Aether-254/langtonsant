import SignBridgeMotion

/-!
# Distant bridges for a stable metric without a common period

The per-horizon assumption enters only to rule out other periods
and to identify the persistent terminal and initial phases. There is
no claim that each of these long brackets itself splits after shifting.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge
open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active Bilateral.Active.Focus Onset.Cost

variable {s : State} {i j k T n a b N R P : Nat} {p : Point}

structure Link (s : State) (P T R n i j : Nat) : Prop extends Span s n i j where
  start : T≤i
  far : ¬Near (run s n).pos (run s i).pos R
  before : i+2*R<n
  after : n+2*R<j
  length : i+4*(R+1)≤j
  terminal : Sink s P (i%P)
  initial : Source s P (j%P)

theorem label (hs : Supply s) (hc : Core s P a b) (T R : Nat) :
    ∃ B, ∀ n i j, B≤n → Span s n i j →
      ¬Near (run s n).pos (run s i).pos (max R b) → Link s P T R n i j := by
  obtain ⟨B,hb⟩ := eventually_prior hs (max T a)
  refine ⟨B,?_⟩
  intro n i j hn hh hu
  obtain ⟨x,y,hx,hp,hy⟩ := join (hb _ _ hn hh.used) hh.used
  obtain ⟨rfl,rfl⟩ := hh.unique hy hp.symm
  have hm := hh.margins hu
  have hf : ¬Near (run s n).pos (run s i).pos R := by
    unfold Near at hu ⊢
    omega
  obtain ⟨hi,hj,hk⟩ := hh.margins hf
  obtain ⟨hl,hr⟩ := ends hc (by omega) hh.toNext (by omega)
  exact ⟨hh,by omega,hf,hi,hj,hk,hl,hr⟩

theorem links (hs : Supply s) (hm : ¬Moves s) (hc : Core s P a b) (T R : Nat) :
    ∃ B, ∀ n, B≤n → ∃ i j, Link s P T R n i j := by
  obtain ⟨U,hu⟩ := label hs hc T R
  obtain ⟨V,hv⟩ := outside hs hm T (max R b)
  refine ⟨max U V,?_⟩
  intro n hn
  obtain ⟨i,j,_,hh,hf⟩ := hv n (by omega)
  exact ⟨_,_,hu _ _ _ (by omega) hh hf⟩

theorem exposed (hs : Supply s) (h : Stable s P) (hp : 0<P) (T : Nat) :
    (¬∃ U v, HighwayFrom s U P v) ↔
      ∀ R, ∃ B, ∀ n, B≤n → ∃ i j, Link s P T R n i j := by
  rw [←shifted_iff hs h hp]
  constructor
  · intro hm R
    obtain ⟨a,b,hc⟩ := core h hp
    exact links hs hm hc T R
  intro he
  apply (spatial_at hs T).mpr
  intro R
  obtain ⟨B,hb⟩ := he R
  refine ⟨B,?_⟩
  intro n hn
  obtain ⟨i,j,hh⟩ := hb n hn
  exact ⟨_,_,hh.start,hh.toSpan,hh.far⟩

theorem finite (hf : FiniteSupport s.board) (h : Stable s P) (hp : 0<P)
    (hn : ¬∃ U v, HighwayFrom s U P v) (T R : Nat) :
    ∃ B, ∀ n, B≤n → ∃ i j, Link s P T R n i j :=
  (exposed (Supply.of_finite hf) h hp T).mp hn R

end LangtonsAnt.SignTrace.Grid.Local.Bridge
