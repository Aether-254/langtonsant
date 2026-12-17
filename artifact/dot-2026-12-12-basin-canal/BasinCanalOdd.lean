import BasinTideReport

/-!
# Odd-rank charges, without consuming any even rank

Use the actual number n of matched peak phases. Neither the
predecessor count nor any of the bonuses counts a query at a
low or at a peak, whether that peak is matched or not.
-/
namespace LangtonsAnt.Basin.Canal
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina
open Delta Estuary Strand Shoal

variable {s : State} {q : Bool} {r c d x y z X lo : Int} {P k m n i j : Nat} {l : List Int}
open Sluice

def charged (s : State) (q : Bool) (x r : Int) (m i : Nat) :=
  OddLayer s q x r m i ∧ Fence s q x (x+m) r i

theorem two (a : Line s q x r m) (h : 1≤m) (p : Row s q (x+1) (r+2) m n) :
    Credit (m+n+2) (charged s q x r m) := by
  obtain ⟨t,g⟩ := Cove.select a h
  apply Cove.both (a.even p) g.gap
  · intro i v
    have := Sluice.length a v
    omega
  · exact fun _ e => Sluice.prev a e
  exact fun _ e => neighbor a.chain e (Jetty.next _ _ _)

theorem bounty (a : Line s q x r m) (p : Row s q (x+1) (r+2) m n)
    (g : Credit j (Bonus s q x r m)) :
    Credit (m+n+j) (charged s q x r m) := by
  have h := a.even p
  have pay : Credit (m+n) (fun i => ∃ j, EvenLayer s q x r m j ∧ j+1=i) := by
    obtain ⟨v,nd,l,w⟩ := h
    refine ⟨v.map Nat.succ,List.Pairwise.map Nat.succ (fun _ _ h e => h (Nat.succ.inj e)) nd,
      by simp [l],?_⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact ⟨j,w _ hj,rfl⟩
  unfold charged
  apply Credit.join pay g
  · rintro i ⟨j,hj,rfl⟩
    exact neighbor a.chain hj (Jetty.next _ _ _)
  · exact fun i b => ⟨b.1,b.2.1⟩
  rintro i ⟨j,hj,rfl⟩ b
  exact b.2.2 j hj rfl

theorem four (a : Line s q x r m) (h : 5≤m) (w : m%3=2) (p : Row s q (x+1) (r+2) m n) :
    Credit (m+Dike.peaks m+4) (charged s q x r m) ∨
      Credit (m+n+4) (charged s q x r m) := by
  by_cases u : Row s q (x+1) (r+2) m (Dike.peaks m+1)
  · left;exact Cove.cut (bounty a u (Sluice.third a (by omega))) (by omega)
  have eq : m=5+3*((m-5)/3) := by omega
  have extra : Credit 4 (Bonus s q x r m) := by
    cases q
    · exact Mill.eastEnd a eq u
    exact Mill.westEnd (w:=x+↑(3*((m-5)/3))) a eq rfl u
  exact .inr (bounty a p extra)

theorem price (a : Line s q x r m) (h : 1≤m) (p : Row s q (x+1) (r+2) m n)
    (v : Aqueduct.charge m ≤ n) :
    ∃ t : Nat, Credit t (charged s q x r m) ∧
      m+n+3 ≤ t+(if m=1 then 1 else 0) ∧ Mill.rate m ≤ m+n+t := by
  rw [Aqueduct.correction h] at v
  by_cases e : m=1
  · subst m
    have : 3≤n := v
    exact ⟨_,two a h p,by simp,by change 10≤1+n+(1+n+2);omega⟩
  have c := bounty a p (Sluice.third a (by omega))
  rw [ite_eq_right e]
  by_cases f : m=2
  · subst m
    have : 6≤n := v
    exact ⟨_,c,by omega,by change 19≤2+n+(2+n+3);omega⟩
  simp only [Mill.rate,ite_eq_right e,ite_eq_right f]
  rw [ite_eq_right (show ¬m≤2 by omega)] at v
  split
  · rename_i w
    by_cases b : Dike.peaks m<n
    · exact ⟨_,c,by omega,by omega⟩
    rcases four a (by omega) w p with u|u <;> exact ⟨_,u,by omega,by omega⟩
  exact ⟨_,c,by omega,by omega⟩

end LangtonsAnt.Basin.Canal
