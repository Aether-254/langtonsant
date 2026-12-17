import SignAgeSpan

/-!
# One right horizon for all requested predecessor ages

The witnesses may change when time or the forbidden patch changes.
D depends on the orbit and on the fixed spatial, count and protected
interval parameters, never on the requested predecessor age A.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Age

open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active
open Bilateral.Active.Focus Bilateral.Active.Compact LangtonsAnt.Onset.Cost

variable {s : State} {P T A W U B D R L n i j : Nat}

def Unlimited (s : State) := ∀ z, Cluster s z → ¬Supply z

theorem blocks (hs : Supply s) (h : Stable s P) (hp : 0<P) (hu : Unlimited s)
    (k m R L : Nat) :
    ∃ D, ∀ T A, ∃ B, ∀ n, B≤n → ∀ X : List Point, X.length≤m →
      ∃ xs : List Point, xs.Nodup ∧ k<xs.length ∧ ∀ p∈xs,
        p∉X ∧ Hunt.Refuge s n D R L p ∧
        ∃ i j, (run s i).pos=p ∧ Old s P T R A D n i j := by
  obtain ⟨U,W,hc⟩ := core h hp
  obtain ⟨D,V,hv⟩ := Hunt.every hu k m (max R W) L
  refine ⟨D,?_⟩
  intro T A
  obtain ⟨M,hm⟩ := usable hs h hp hc T R A D L
  refine ⟨max M V,?_⟩
  intro n hn X hl
  obtain ⟨xs,hd,hk,hx⟩ := hv n (by omega) X hl
  refine ⟨xs,hd,hk,?_⟩
  intro p hq
  obtain ⟨ha,hb⟩ := hx p hq
  refine ⟨ha,?_,hm n p (by omega) hb⟩
  obtain ⟨j,hj,ht,he,hr,hh,hb',hf⟩ := hb
  refine ⟨j,hj,ht,he,hr,hh,hb',?_⟩
  intro q hq hl
  have hy := hf q hq hl
  unfold Near at hy ⊢
  omega

def FrequentOld (s : State) (P D : Nat) :=
  ∀ T A, ∃ B, ∀ n, B≤n → ∃ i j, Old s P T 0 A D n i j

theorem fixed (hs : Supply s) (h : Stable s P) (hp : 0<P) (hu : Unlimited s) :
    ∃ D, 0<D ∧ FrequentOld s P D := by
  obtain ⟨D,hd⟩ := blocks hs h hp hu 0 0 0 0
  have hh : FrequentOld s P D := by
    intro T A
    obtain ⟨B,hb⟩ := hd T A
    refine ⟨B,?_⟩
    intro n hn
    obtain ⟨xs,_,hl,hx⟩ := hb n hn [] (by simp)
    cases xs with
    | nil => simp at hl
    | cons p xs =>
      obtain ⟨_,_,i,j,_,he⟩ := hx p (by simp)
      exact ⟨i,j,he⟩
  obtain ⟨B,hb⟩ := hh 0 0
  obtain ⟨i,j,hj⟩ := hb B (Nat.le_refl _)
  have ht := hj.after
  have hu' := hj.soon
  exact ⟨D,by omega,hh⟩

theorem ends_at (h : FrequentOld s P D) (T A : Nat) :
    ∃ B, ∀ n, B≤n → ∃ i j, T≤i ∧ i+A<n ∧ n<j ∧ j<n+D ∧
      Next s i j ∧ readColor s i=false ∧ readColor s j=true ∧
      Sink s P (i%P) ∧ Source s P (j%P) := by
  obtain ⟨B,hb⟩ := h T A
  refine ⟨B,?_⟩
  intro n hn
  obtain ⟨i,j,hj⟩ := hb n hn
  have ht := hj.after
  exact ⟨i,j,hj.start,hj.aged,by omega,hj.soon,hj.toNext,
    hj.toSpan.white,hj.toSpan.black,hj.terminal,hj.initial⟩

end LangtonsAnt.SignTrace.Grid.Local.Limit.Age
