import SignTicketGrowth

/-!
# Strict records and unbounded return lengths

A usable strict record is a rise beyond both the previous endpoint
and the next empty-window start. The first such rise can be found
before the current tickets expire, once relative horizons diverge.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket
open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active Bilateral.Active.Focus
open Pigment BlackCountBound.Lexicon

variable {s : State} {t i j k n A B C D P T M N R : Nat} {p : Point}

theorem bounded (hs : Supply s) (hm : Moves s) :
    ∃ M, ∀ n, front hs n≤n+M := by
  obtain ⟨T,P,v,hp,_,ht⟩ := hm
  refine ⟨front hs (T+P),?_⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n≤T+P
    · have := mono hs hn
      omega
    have he := periodic hs ht (show T≤n-P by omega)
    rw [Nat.sub_add_cancel (by omega : P≤n)] at he
    have := ih (n-P) (by omega)
    omega

theorem first_up (hs : Supply s) (ht : t≤n) (hu : n≤front hs t)
    (hg : front hs t<front hs n) :
    ∃ i j, t≤i ∧ i<n ∧ front hs i=front hs t ∧ Record s i j := by
  obtain ⟨u,⟨hl,hv⟩,hm⟩ := exists_first_nat
    (fun u => t≤u ∧ front hs t<front hs u) ⟨n,ht,hg⟩
  have hn : u≤n := Nat.le_of_not_gt fun he => hm n he ⟨ht,hg⟩
  have h₁ : t<u := Nat.lt_of_le_of_ne hl (fun e => by rw [e] at hv;omega)
  have h₂ : front hs (u-1)=front hs t := by
    apply Nat.le_antisymm _ (mono hs (by omega))
    exact Nat.le_of_not_gt fun he => hm (u-1) (by omega) ⟨by omega,he⟩
  have h₃ : max (front hs (u-1)) (u-1+1)<front hs (u-1+1) := by
    rw [show u-1+1=u by omega]
    omega
  obtain ⟨j,hj⟩ := (leap (spec hs _) (spec hs _)).mp h₃
  exact ⟨_,_,by omega,by omega,h₂,hj⟩

theorem next_up {hs : Supply s} (hd : Diverges hs) (R : Nat) :
    ∃ V, ∀ t, V≤t → ∃ i j,
      t≤i ∧ front hs i=front hs t ∧ i+R+2<front hs t ∧ Record s i j := by
  obtain ⟨V,hv⟩ := hd (R+2)
  refine ⟨V,?_⟩
  intro t ht
  have he := hv t ht
  let n := front hs t-(R+2)
  have hn : n+R+2=front hs t := by unfold n;omega
  have hm := hv n (by omega)
  obtain ⟨i,j,hi,hl,hx,hj⟩ := first_up hs (show t≤n by omega) (by omega) (by omega)
  exact ⟨_,_,hi,hx,by omega,hj⟩

theorem records (hs : Supply s) :
    ¬Moves s ↔ ∀ B, ∃ i j, B≤i ∧ i+B<j ∧ Record s i j := by
  constructor
  · intro hm B
    obtain ⟨V,hv⟩ := next_up ((growth hs).mpr hm) B
    obtain ⟨i,j,hi,he,hu,hr⟩ := hv (max V B) (by omega)
    have ha := hr.start (spec hs _)
    exact ⟨_,_,by omega,by omega,hr⟩
  intro h hm
  obtain ⟨M,hM⟩ := bounded hs hm
  obtain ⟨i,j,_,hj,hh⟩ := h M
  have he := hh.finish (spec hs _) (spec hs _)
  have ht := hM (i+1)
  omega

end LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket
