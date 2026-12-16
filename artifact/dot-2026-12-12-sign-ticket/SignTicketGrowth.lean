import SignTicketUpdate

/-!
# Relative horizons on and off translating tails

The divergent quantity is A(t)−t. The absolute endpoint is
nondecreasing even on a translating orbit. The language bounds
count distinct cuts, not how late an exceptional cut can occur.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket
open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active Bilateral.Active.Focus
open Pigment BlackCountBound.Lexicon

variable {s : State} {t i j k n A B C D P T M N R : Nat} {p : Point}

def Diverges (hs : Supply s) :=
  ∀ M, ∃ V, ∀ t, V≤t → t+M<front hs t

theorem first_use (h : At s t A) :
    A=t+N+1 ↔ Soon (run s t) (N+1) ∧ Ledger.First (run s t) N ∧
      readColor (run s t) N=true := by
  rw [←Language.fresh_black,h.slice]
  omega

theorem compare (h : At s t A) (g : Delta.EndAt s t D) : A≤D := by
  apply h.bound.mpr
  refine ⟨g.lo,?_⟩
  intro j hj
  apply Nat.lt_of_not_ge
  intro hh
  have he := g.clear _ hh
  rw [Delta.atSite,hj.ink] at he
  contradiction

theorem growth (hs : Supply s) : Diverges hs ↔ ¬Moves s := by
  constructor
  · intro hd hm
    obtain ⟨M,hM⟩ := (temporal s).mpr ⟨hs,hm⟩
    obtain ⟨V,hv⟩ := hd M
    obtain ⟨t,ht,hh⟩ := hM V
    exact Nat.not_le_of_lt (hv t ht) ((spec hs t).horizon.mp hh)
  intro hm M
  apply Classical.byContradiction
  intro hn
  apply hm
  apply ((temporal s).mp ?_).2
  refine ⟨M,?_⟩
  intro V
  apply Classical.byContradiction
  intro he
  exact hn ⟨V,fun t ht => Nat.lt_of_not_ge fun hh =>
    he ⟨t,ht,(spec hs t).horizon.mpr hh⟩⟩

theorem charge (hs : Supply s) (hm : ¬Moves s)
    {l : List Nat} (hl : l.Nodup) (hh : ∀ i∈l, front hs i≤i+M) :
    l.length≤count M :=
  Language.charge hl (Language.before hm l)
    fun i hi => (spec hs i).horizon.mpr (hh i hi)

theorem window (hs : Supply s) (hm : ¬Moves s) (h : N≤M)
    {l : List Nat} (hl : l.Nodup)
    (hh : ∀ i∈l, N<front hs i-i ∧ front hs i-i≤M) :
    l.length≤count M-count N :=
  Language.slice_charge h hl (Language.before hm l)
    fun i hi => (spec hs i).slice.mpr (hh i hi)

theorem periodic (hs : Supply s) {v : Point} (ht : HighwayFrom s T P v) (hi : T≤i) :
    front hs (i+P)=front hs i+P := by
  have hh := Language.match_shift (s:=s) (i:=i) (P:=P) (v:=v) (fun k hk =>
    ht k (by omega))
  have he (M : Nat) : front hs i≤i+M ↔ front hs (i+P)≤i+P+M := by
    rw [←(spec hs i).horizon,←(spec hs (i+P)).horizon]
    exact hh.same
  have ha := (spec hs i).lo
  have hb := (spec hs (i+P)).lo
  have hc := he (front hs i-i)
  have hd := he (front hs (i+P)-(i+P))
  omega

end LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket
