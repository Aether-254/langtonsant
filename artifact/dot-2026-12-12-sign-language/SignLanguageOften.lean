import SignLanguageCost

/-!
# A finite count test equivalent to recurrence in a slice

One occurrence on a translating suffix repeats with the period. In
particular the exclusion of the smaller first-use horizon survives
the shift as well; mere monotonicity of Soon would not suffice.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge.Language
open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active Bilateral.Active.Focus
open Pigment BlackCountBound
open BlackCountBound.Lexicon (count)

variable {s t : State} {M N T n a b : Nat} {w u : List Bool}

theorem match_shift {i P : Nat} {v : Point} (ht : HighwayFrom s i P v) :
    Match (run s i) (run s (i+P)) := by
  have he := Oblique.Clock.reads_iff.mpr (show ∃ w, HighwayFrom s i P w from ⟨v,ht⟩)
  intro k
  have hh := he (i+k) (by omega)
  rw [readColor,readColor,←run_add,←run_add,show i+P+k=i+k+P by omega]
  exact hh.symm

theorem Slice.shift (h : Match s t) (hs : Slice s N M) : Slice t N M :=
  ⟨h.same.mp hs.1,fun he => hs.2 (h.same.mpr he)⟩

theorem Slice.often {i : Nat} (hs : Slice (run s i) N M)
    (ht : Translates s i) : Often (fun u => Slice u N M) s := by
  obtain ⟨P,v,hp,_,hh⟩ := ht
  have rep (k : Nat) : Slice (run s (i+k*P)) N M := by
    induction k with
    | zero => simpa using hs
    | succ k ih =>
      rw [Nat.succ_mul,←Nat.add_assoc]
      exact ih.shift (match_shift (v:=v) (fun j hj => hh j (by omega)))
  intro B
  have hm := Nat.le_mul_of_pos_right B hp
  exact ⟨_,by omega,rep B⟩

theorem slice_often (s : State) (h : N≤M) :
    Often (fun t => Slice t N M) s ↔ Many (fun t => Slice t N M) s (count M-count N) := by
  constructor
  · intro hh
    obtain ⟨l,hl,hc,he⟩ := hh.list (count M-count N+1)
    exact ⟨l,hl,hc,by omega⟩
  rintro ⟨l,hl,hc,hk⟩
  apply Classical.byContradiction
  intro hn
  have hb : Before s l := fun i hi ht => hn ((hc i hi).often ht)
  exact Nat.not_le_of_lt hk (slice_charge h hl hb hc)

end LangtonsAnt.SignTrace.Grid.Local.Bridge.Language
