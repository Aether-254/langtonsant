import SignLanguageTest

/-!
# Exact first-use language counts and temporal prices

For a legal (N+1)-word, membership in the one-step roster is
independent of the ambient state chosen to produce that word.
The word alone does not certify that this state is Soon (N+1).
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge.Language
open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active Bilateral.Active.Focus
open Pigment BlackCountBound
open BlackCountBound.Lexicon (count)

variable {s t : State} {M N T n a b : Nat} {w u : List Bool}

theorem last_bit (s : State) (N : Nat) :
    Ledger.tape s (N+1)∈stratum N (N+1) ↔
      Ledger.First s N ∧ readColor s N=true := by
  let t := base (Ledger.tape s (N+1))
  have he : Ledger.tape t (N+1)=Ledger.tape s (N+1) := (build (listed s _)).1
  have hn := shorten (Nat.le_succ N) he
  have hb := Ledger.tape_eq.mp he N (Nat.lt_succ_self _)
  have hf : Ledger.First t N ↔ Ledger.First s N := by
    rw [←Prism.bit,←Prism.bit,hn]
  rw [canonical (Nat.le_succ _) (listed s _),fresh_black,
    and_iff_right (soon (listed s _)),hf,hb]

theorem last_count (N : Nat) :
    (stratum N (N+1)).Nodup ∧
    (stratum N (N+1)).length=count (N+1)-count N ∧
    ∀ w, w∈stratum N (N+1) ↔
      ∃ s, Ledger.tape s (N+1)=w ∧ Ledger.First s N ∧ readColor s N=true := by
  refine ⟨stratum_nodup _ _,size (Nat.le_succ _),?_⟩
  intro w
  constructor
  · intro hw
    obtain ⟨s,rfl⟩ := Prism.tree_iff.mp (stratum_mem.mp hw).1
    exact ⟨s,rfl,(last_bit _ _).mp hw⟩
  rintro ⟨s,rfl,hb⟩
  exact (last_bit _ _).mpr hb

theorem first_use_cost {l : List Nat} (hl : l.Nodup) (hb : Before s l)
    (hh : ∀ i∈l, Soon (run s i) (N+1) ∧ Ledger.First (run s i) N ∧
      readColor (run s i) N=true) : l.length≤count (N+1)-count N :=
  slice_charge (Nat.le_succ N) hl hb fun i h => fresh_black.mpr (hh i h)

theorem geometric_cost {l : List Nat} (hm : ¬Moves s) (hd : Soon (run s T) N)
    (hl : l.Nodup) (hh : ∀ n∈l, T+N+a≤n ∧ ¬Wide s T a b n) :
    l.length≤min (2^(a+b+1)) (Lexicon.geometric (a+b+1)) := by
  have h := time_cost hm hd hl hh
  exact Nat.le_min.mpr ⟨Nat.le_trans h (Lexicon.binary _),Nat.le_trans h (Lexicon.priced _)⟩

end LangtonsAnt.SignTrace.Grid.Local.Bridge.Language
