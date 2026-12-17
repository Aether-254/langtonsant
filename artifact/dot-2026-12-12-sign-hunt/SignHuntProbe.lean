import SignTraceLimit

/-!
# Uniform open observations on physical read limits

A test revealed by the first N reads must stay true when the horizon
is enlarged. If every actual read limit along a family of starts
passes at some finite horizon, one common horizon works at all
sufficiently late starts in that family. The family may be finite.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Hunt

open Bilateral Bilateral.Active Bilateral.Active.Focus Bilateral.Active.Compact

variable {s z : State} {P : State → Nat → Prop} {S : Nat → Prop}

structure Probe (P : State → Nat → Prop) : Prop where
  mono : ∀ {z i j}, i≤j → P z i → P z j
  reads : ∀ {s z n}, (∀ i, i<n → readColor s i=readColor z i) → (P s n ↔ P z n)

theorem escape (q : Nat → Nat) (N : Nat) : ∃ B, ∀ j, B≤q j → N≤j := by
  induction N with
  | zero => exact ⟨0,by intro j _;omega⟩
  | succ N ih =>
    obtain ⟨B,hb⟩ := ih
    refine ⟨B+q N+1,?_⟩
    intro j hj
    have hx := hb j (by omega)
    have hn : j≠N := by
      intro he
      rw [he] at hj
      omega
    omega

theorem uniform (h : Probe P) :
    (∀ z, Along s S z → ∃ N, P z N) ↔
    ∃ N B, ∀ t, B≤t → S t → P (run s t) N := by
  constructor
  · intro he
    apply Classical.byContradiction
    intro hf
    have alt (m : Nat) : ∃ t, m≤t ∧ S t ∧ ¬P (run s t) m := by
      apply Classical.byContradiction
      intro hb
      exact hf ⟨m,m,fun t ht hs => Classical.byContradiction
        (fun hh => hb ⟨t,ht,hs,hh⟩)⟩
    let q := fun m => Classical.choose (alt m)
    have hq (m : Nat) : m≤q m ∧ S (q m) ∧ ¬P (run s (q m)) m :=
      Classical.choose_spec (alt m)
    have hF : Frequent (fun t => ∃ m, q m=t) :=
      fun B => ⟨q B,(hq B).1,B,rfl⟩
    obtain ⟨z,hz⟩ := extract s hF
    have ha : Along s S z := by
      intro N B
      obtain ⟨_,ht,⟨m,rfl⟩,hh⟩ := hz N B
      exact ⟨_,ht,(hq m).2.1,hh⟩
    obtain ⟨N,hN⟩ := he z ha
    obtain ⟨B,hb⟩ := escape q N
    obtain ⟨_,ht,⟨m,rfl⟩,hh⟩ := hz N B
    apply (hq m).2.2
    apply h.mono (hb m ht)
    apply (h.reads (s:=run s (q m)) (z:=z) ?_).mpr hN
    intro i hi
    rw [readColor,←run_add]
    exact hh i hi
  rintro ⟨N,B,hb⟩ z hz
  obtain ⟨t,ht,hs,hh⟩ := hz N B
  refine ⟨N,(h.reads (s:=run s t) ?_).mp (hb t ht hs)⟩
  intro i hi
  rw [readColor,←run_add]
  exact hh i hi

end LangtonsAnt.SignTrace.Grid.Local.Limit.Hunt
