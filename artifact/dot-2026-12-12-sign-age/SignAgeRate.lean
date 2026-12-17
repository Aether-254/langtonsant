import SignAgeDense

/-!
# Fixed horizons survive the passage to all active limits

The lower bound k holds in every length kD prefix of every limit.
In the source it holds on all sufficiently late kD windows for each
fixed k. No common starting time for all lengths is deduced.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Age

open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active
open Bilateral.Active.Focus Bilateral.Active.Compact

variable {s z : State} {P D n i j a k N : Nat} {S : Nat → Prop}

theorem finite_probe {F : State → Nat → Prop} (h : Hunt.Probe F) (N : Nat) :
    (∀ z, Along s S z → F z N) ↔ ∃ B, ∀ t, B≤t → S t → F (run s t) N := by
  constructor
  · intro he
    apply Classical.byContradiction
    intro ht
    have hf : Frequent (fun t => S t ∧ ¬F (run s t) N) := by
      intro B
      apply Classical.byContradiction
      intro hb
      exact ht ⟨B,fun t ht hs => Classical.byContradiction
        fun hn => hb ⟨t,ht,hs,hn⟩⟩
    obtain ⟨z,hz⟩ := extract s hf
    have hv : Along s S z := by
      intro M U
      obtain ⟨t,hu,⟨hs,_⟩,hh⟩ := hz M U
      exact ⟨t,hu,hs,hh⟩
    obtain ⟨t,_,⟨_,hn⟩,hh⟩ := hz N 0
    apply hn
    apply (h.reads (s:=run s t) ?_).mpr (he z hv)
    intro i hi
    rw [readColor,←run_add]
    exact hh i hi
  rintro ⟨B,hb⟩ z hz
  obtain ⟨t,ht,hs,he⟩ := hz N B
  apply (h.reads (z:=z) ?_).mp (hb t ht hs)
  intro i hi
  rw [readColor,←run_add]
  exact he i hi

def Rate (s : State) (D : Nat) :=
  ∀ k, ∃ B, ∀ t, B≤t → Hunt.Seen k (run s t) (k*D)

theorem rate_iff :
    Rate s D ↔ ∀ z, Cluster s z → ∀ k, Hunt.Found k z (k*D) := by
  constructor
  · intro h z hz k
    obtain ⟨B,hb⟩ := h k
    exact ((finite_probe (Hunt.seen_probe k) _).mpr
      ⟨B,fun t ht _ => hb t ht⟩ z hz).found
  intro h k
  obtain ⟨B,hb⟩ := (finite_probe (s:=s) (S:=fun _ => True)
    (Hunt.seen_probe k) (k*D)).mp (fun z hz => (h z hz k).seen)
  exact ⟨B,fun t ht => hb t ht trivial⟩

theorem FrequentOld.rate (h : FrequentOld s P D) : Rate s D :=
  rate_iff.mpr fun _ hz => (h.dense hz).found

theorem Rate.infinite (h : Rate s D) : Unlimited s := by
  apply Hunt.criterion.mpr
  intro k
  exact ⟨(k+1)*D,h (k+1)⟩

end LangtonsAnt.SignTrace.Grid.Local.Limit.Age
