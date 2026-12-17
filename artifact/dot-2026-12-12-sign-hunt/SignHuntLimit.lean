import SignHuntRoster

/-!
# Compactness with a fixed stock threshold

A read limit with at most k active black sites exists exactly when
every finite horizon admits arbitrarily late selected cuts revealing
at most k. The limit may have any number of unused black sites.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Hunt

open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active
open Bilateral.Active.Focus Bilateral.Active.Compact

variable {s z : State} {N i j k : Nat} {S : Nat → Prop}

theorem seen_probe (k : Nat) : Probe (Seen k) := by
  constructor
  · intro s i j hi hh
    exact ((found_probe k).mono hi hh.found).seen
  intro s z n h
  have he := (found_probe k).reads h
  exact ⟨fun hh => (he.mp hh.found).seen,fun hh => (he.mpr hh.found).seen⟩

theorem extend (hc : ¬Cap s k) (h : Seen k s N) : ∃ M, Seen (k+1) s M := by
  obtain ⟨xs,hd,hl,hx⟩ := h
  have hh : ∃ p, Used s p ∧ p∉xs := by
    apply Classical.byContradiction
    intro he
    exact hc ⟨xs,Nat.le_of_eq hl,fun p hu =>
      Classical.byContradiction fun hn => he ⟨p,hu,hn⟩⟩
  obtain ⟨p,⟨⟨i,hi⟩,hb⟩,hn⟩ := hh
  refine ⟨N+i+1,p::xs,List.nodup_cons.mpr ⟨hn,hd⟩,by rw [List.length_cons,hl],?_⟩
  intro q hq
  rcases List.mem_cons.mp hq with rfl|hm
  · exact ⟨hb,i,by omega,hi⟩
  obtain ⟨ha,j,hj,he⟩ := hx _ hm
  exact ⟨ha,j,by omega,he⟩

theorem overflow : ¬Cap s k ↔ ∃ N, Seen (k+1) s N := by
  refine ⟨?_,?_⟩
  · intro h
    induction k with
    | zero => exact extend h (N:=0) ⟨[],by simp⟩
    | succ k ih =>
      have hp : ¬Cap s k := by
        rintro ⟨xs,hx,hi⟩
        exact h ⟨xs,by omega,hi⟩
      obtain ⟨N,hN⟩ := ih hp
      exact extend h hN
  rintro ⟨_,h⟩ hc
  have := h.le_cap hc
  omega

theorem threshold :
    (∀ z, Along s S z → ¬Cap z k) ↔
      ∃ N B, ∀ t, B≤t → S t → Seen (k+1) (run s t) N := by
  simp only [overflow]
  exact uniform (seen_probe _)

theorem small_limit :
    (∃ z, Along s S z ∧ Cap z k) ↔
      ∀ N B, ∃ t, B≤t ∧ S t ∧ ¬Seen (k+1) (run s t) N := by
  constructor
  · rintro ⟨z,hz,hc⟩ N B
    obtain ⟨t,ht,hs,hh⟩ := hz N B
    refine ⟨t,ht,hs,?_⟩
    intro hv
    have hq : Seen (k+1) z N := by
      apply ((seen_probe _).reads (s:=run s t) ?_).mp hv
      intro i hi
      rw [readColor,←run_add]
      exact hh i hi
    exact overflow.mpr ⟨N,hq⟩ hc
  intro h
  apply Classical.byContradiction
  intro hn
  have hm : ∀ z, Along s S z → ¬Cap z k := fun z hz he => hn ⟨z,hz,he⟩
  obtain ⟨N,B,hb⟩ := threshold.mp hm
  obtain ⟨t,ht,hs,hx⟩ := h N B
  exact hx (hb t ht hs)

theorem unlimited :
    (∀ z, Along s S z → ¬Supply z) ↔
      ∀ k, ∃ N B, ∀ t, B≤t → S t → Seen (k+1) (run s t) N := by
  constructor
  · exact fun h k => threshold.mp fun z hz hc => h z hz hc.supply
  rintro h z hz ⟨xs,hx⟩
  exact threshold.mpr (h xs.length) z hz ⟨xs,Nat.le_refl _,fun p => (hx.mem p).mpr⟩

end LangtonsAnt.SignTrace.Grid.Local.Limit.Hunt
