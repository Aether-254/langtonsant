import SignTraceHunt
import SignTraceBridge

/-!
# Closing each bounded-horizon discovery from the past

The initial source has finite future-active ink; unqueried ink may
be infinite. For any chosen lower cutoff on the predecessor, this
ensures that every sufficiently late black first discovery has an
earlier white departure after that cutoff.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Age

open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active
open Bilateral.Active.Focus Bilateral.Active.Compact LangtonsAnt.Onset.Cost

variable {s : State} {p : Point} {P T A W U B D R L n i j : Nat}

structure Old (s : State) (P T R A D n i j : Nat) : Prop
    extends Bridge.Link s P T R n i j where
  aged : i+A<n
  soon : j<n+D

theorem join (h : Hunt.Refuge s n D R L p)
    (hp : ∀ q, Used (run s n) q → ∃ i, T≤i ∧ i<n ∧ (run s i).pos=q) :
    ∃ i j, T≤i ∧ (run s i).pos=p ∧ Bridge.Span s n i j ∧ j<n+D ∧
      ¬Near (run s n).pos p R := by
  obtain ⟨j,hj,ht,he,_,hh,hb,hr⟩ := h
  have hu : Used (run s n) p := by
    refine ⟨⟨j-n,?_⟩,hb _ (by omega) (by omega)⟩
    rw [←run_add,Nat.add_sub_cancel' (by omega : n≤j),he]
  obtain ⟨i,hi,hl,hq,ho⟩ := Bridge.earlier (hp p hu)
  refine ⟨i,j,hi,hq,⟨⟨by omega,hq.trans he.symm,?_⟩,hl,by omega,?_⟩,ht,
    hr _ (by omega) (by omega)⟩
  · intro k hk hm
    rw [hq]
    by_cases hx : k<n
    · exact ho k hk hx
    · exact hh k (by omega) hm
  rw [hq]
  exact hu.2

theorem push_back (hc : Core s P U W)
    (hd : ∀ i d, B≤i → W<d → d≤A+D → ¬Hit s i d)
    (hi : max T (max U B)≤i) (hs : Bridge.Span s n i j) (hj : j<n+D)
    (hf : ¬Near (run s n).pos (run s i).pos (max R W)) :
    Old s P T R A D n i j := by
  have ho := hs.order
  have hm := hs.margins hf
  have hg : W<j-i := by omega
  have hh : A+D<j-i := by
    apply Nat.lt_of_not_ge
    intro he
    apply hd i (j-i) (by omega) hg he
    rw [Hit,Delta.Same,Nat.add_sub_cancel' (by omega : i≤j),hs.same]
  have hu : ¬Near (run s n).pos (run s i).pos R := by
    unfold Near at hf ⊢
    omega
  obtain ⟨hb,ha,hl⟩ := hs.margins hu
  obtain ⟨ht,he⟩ := ends hc (by omega) hs.toNext hg
  exact ⟨⟨hs,by omega,hu,hb,ha,hl,ht,he⟩,by omega,hj⟩

theorem usable (hs : Supply s) (h : Stable s P) (hp : 0<P) (hc : Core s P U W)
    (T R A D L : Nat) :
    ∃ B, ∀ n p, B≤n → Hunt.Refuge s n D (max R W) L p →
      ∃ i j, (run s i).pos=p ∧ Old s P T R A D n i j := by
  obtain ⟨V,hv⟩ := desert h hp hc (A+D)
  obtain ⟨B,hb⟩ := Bridge.eventually_prior hs (max T (max U V))
  refine ⟨B,?_⟩
  intro n p hn hh
  obtain ⟨i,j,hi,he,hg,hj,hf⟩ := join hh (fun q => hb n q hn)
  exact ⟨i,j,he,push_back hc hv hi hg hj (by rwa [he])⟩

end LangtonsAnt.SignTrace.Grid.Local.Limit.Age
