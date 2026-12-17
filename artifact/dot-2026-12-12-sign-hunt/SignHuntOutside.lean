import SignHuntLimit

/-!
# Simultaneous witnesses outside an adaptive forbidden patch

The forbidden list may change with the cut and may be chosen after
inspecting the orbit. The observation horizon is fixed beforehand.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Hunt

open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active
open Bilateral.Active.Focus Bilateral.Active.Compact

variable {s z : State} {N m R L k : Nat} {S : Nat → Prop} {xs : List Point}

theorem prune (h : xs.Nodup) (X : List Point) :
    ∃ ys : List Point, ys.Nodup ∧ xs.length≤ys.length+X.length ∧
      ∀ p∈ys, p∈xs ∧ p∉X := by
  induction X with
  | nil => exact ⟨xs,h,by simp⟩
  | cons q X ih =>
    obtain ⟨ys,hd,hl,hh⟩ := ih
    refine ⟨ys.erase q,hd.erase _,?_,?_⟩
    · rw [List.length_erase,List.length_cons]
      split <;> omega
    intro p hp
    obtain ⟨hne,hm⟩ := hd.mem_erase_iff.mp hp
    obtain ⟨hx,hu⟩ := hh p hm
    exact ⟨hx,by simp [hne,hu]⟩

def Outside (s : State) (k N : Nat) (X : List Point) :=
  ∃ xs : List Point, xs.Nodup ∧ k≤xs.length ∧
    ∀ p ∈ xs, p∉X ∧ s.board p=true ∧
      ∃ i, i<N ∧ (run s i).pos=p ∧ FirstVisitAt s i ∧ readColor s i=true

theorem Seen.outside (h : Seen (k+m) s N) (X : List Point) (hl : X.length≤m) :
    Outside s k N X := by
  obtain ⟨xs,hd,hx,hv⟩ := h
  obtain ⟨ys,hy,hm,he⟩ := prune hd X
  refine ⟨ys,hy,by omega,?_⟩
  intro p hp
  obtain ⟨hh,hn⟩ := he p hp
  obtain ⟨hb,ha⟩ := hv p hh
  obtain ⟨i,hi,hu,hi'⟩ := earliest hb ha
  exact ⟨hn,hb,i,hi,hi',hu⟩

theorem outside (h : ∀ z, Along s S z → ¬Supply z) (k m : Nat) :
    ∃ N B, ∀ t, B≤t → S t → ∀ X : List Point, X.length≤m →
      Outside (run s t) (k+1) N X := by
  obtain ⟨N,B,hb⟩ := unlimited.mp h (k+m)
  refine ⟨N,B,?_⟩
  intro t ht hs X hl
  have hu := hb t ht hs
  rw [show k+m+1=k+1+m by omega] at hu
  exact hu.outside X hl

end LangtonsAnt.SignTrace.Grid.Local.Limit.Hunt
