import SignBridgePrior

/-!
# The unique black bracket at a cut

At cut n the board is observed just before query n. Hence one
endpoint is strictly earlier, and the other may equal n.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge
open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active Bilateral.Active.Focus Onset.Cost

variable {s : State} {i j k T n a b N R P : Nat} {p : Point}

structure Span (s : State) (n i j : Nat) : Prop extends Next s i j where
  left : i<n
  right : n≤j
  ink : (run s n).board (run s i).pos=true

theorem earlier (h : ∃ i, T≤i ∧ i<n ∧ (run s i).pos=p) :
    ∃ i, T≤i ∧ i<n ∧ (run s i).pos=p ∧
      ∀ k, i<k → k<n → (run s k).pos≠p := by
  let A := fun d => ∃ i, T≤i ∧ i<n ∧ (run s i).pos=p ∧ n-i=d
  obtain ⟨u,hu,hv,hw⟩ := h
  obtain ⟨d,⟨i,hi,hj,hp,he⟩,hm⟩ := exists_first_nat A ⟨_,u,hu,hv,hw,rfl⟩
  exact ⟨i,hi,hj,hp,fun k hk hl hq =>
    hm (n-k) (by omega) ⟨k,by omega,hl,hq,rfl⟩⟩

theorem later (h : Scanned (run s n) p) :
    ∃ j, n≤j ∧ (run s j).pos=p ∧ ∀ k, n≤k → k<j → (run s k).pos≠p := by
  obtain ⟨i,hi⟩ := h
  rw [←run_add] at hi
  obtain ⟨j,⟨hj,hp⟩,hm⟩ :=
    exists_first_nat (fun k => n≤k ∧ (run s k).pos=p) ⟨_,by omega,hi⟩
  exact ⟨j,hj,hp,fun k hk hl hq => hm k hl ⟨hk,hq⟩⟩

theorem join (h : ∃ i, T≤i ∧ i<n ∧ (run s i).pos=p) (hu : Used (run s n) p) :
    ∃ i j, T≤i ∧ (run s i).pos=p ∧ Span s n i j := by
  obtain ⟨i,hi,hl,hp,ha⟩ := earlier h
  obtain ⟨j,hr,hq,hb⟩ := later hu.1
  refine ⟨i,j,hi,hp,⟨⟨by omega,hp.trans hq.symm,?_⟩,hl,hr,by rw [hp];exact hu.2⟩⟩
  intro k hk hm
  rw [hp]
  by_cases hn : k<n
  · exact ha k hk hn
  exact hb k (by omega) hm

theorem Span.used (h : Span s n i j) : Used (run s n) (run s i).pos :=
  ⟨⟨j-n,by rw [←run_add,Nat.add_sub_cancel' h.right,h.same]⟩,h.ink⟩

theorem Span.unique (h : Span s n i j) (g : Span s n a b)
    (hp : (run s i).pos=(run s a).pos) : i=a ∧ j=b := by
  have hi := h.left
  have hj := h.right
  have ha := g.left
  have hb := g.right
  by_cases h₁ : i<a
  · exact (h.clear _ h₁ (by omega) hp.symm).elim
  by_cases h₂ : a<i
  · exact (g.clear _ h₂ (by omega) hp).elim
  by_cases h₃ : j<b
  · exact (g.clear _ (by omega) h₃ (h.same.symm.trans hp)).elim
  by_cases h₄ : b<j
  · exact (h.clear _ (by omega) h₄ (g.same.symm.trans hp.symm)).elim
  omega

theorem exactly (hd : Soon (run s T) N) (hn : T+N≤n) :
    Used (run s n) p ↔ ∃ i j, T≤i ∧ (run s i).pos=p ∧ Span s n i j := by
  constructor
  · exact fun hu => join (prior hd hn hu) hu
  rintro ⟨i,j,_,rfl,hh⟩
  exact hh.used

end LangtonsAnt.SignTrace.Grid.Local.Bridge
