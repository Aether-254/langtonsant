import BasinLagoonBill

/-!
# A finite list of contacts by actual column starts

As in the four-rank Dam argument, split into maximal runs of
the selected list. The intervening column need not be absent
from the trajectory itself.
-/
namespace LangtonsAnt.Basin.Lagoon
open Grid Gulf Pier Jetty Buoy Quay Marina Delta Estuary

open Dam
variable {s : State} {q : Bool} {A B r : Int} {l : List Int} {F : Int → Prop}

theorem account (w : Rim s q A B r) (gap : ¬F (A-1))
    (hit : ∀ t, F t → At s q t (r-t)) : Bill s q A B r F := by
  suffices aux : ∀ (n : Nat) (x : Int), B-x≤n → Rim s q x B r → ¬F (x-1) →
      Bill s q x B r F from aux (B-A).toNat A (by omega) w gap
  intro n
  induction n with
  | zero =>
    intro x hl u _
    have := u.order
    rw [show B=x by omega]
    exact Bill.none _ _ _ _ _
  | succ n ih =>
    intro x hl u g
    have := u.order
    by_cases he : x=B
    · rw [he];exact Bill.none _ _ _ _ _
    by_cases e : F x
    · obtain ⟨m,hp,hz,d,k⟩ := opening (B:=B) (by omega) e
      have a : Run s q x r m :=
        ⟨u.restrict (by omega) (by omega) hz,fun t l h => hit _ (d t l h)⟩
      have v := Bill.run a hp g d
      by_cases hb : x+m=B
      · rwa [hb] at v
      have hg := k.resolve_left hb
      have rest := ih (x+m+1) (by omega) (u.restrict (by omega) (by omega) (by omega))
        (by rw [show x+m+1-1=x+m by omega];exact hg)
      exact v.join rest (by omega) (by omega) hg
    have rest := ih (x+1) (by omega) (u.restrict (by omega) (by omega) (by omega))
      (by rw [show x+1-1=x by omega];exact e)
    exact rest.skip e


theorem peaks (w : Rim s q A B r) (u : Listed s q A B r l) :
    ∃ d : List Int, ∃ k : Nat, d.Nodup ∧
      (∀ t, t∈d ↔ t∈l ∧ t-1∉l) ∧
      3*l.length ≤ k+d.length ∧ 11*l.length ≤ 3*k+7*d.length ∧
      Credit k (Peak s q A B r (fun t => t∈l)) := by
  let F := fun t => t∈l
  have gap : ¬F (A-1) := by
    intro h
    have := u.2 _ h
    omega
  obtain ⟨hits,d,k,p,v,e,f,g⟩ := account w gap (fun i h => (u.2 i h).2.2)
  have ab : l ⊆ hits := fun i h => (p.2 i).mpr ⟨(u.2 i h).1,(u.2 i h).2.1,h⟩
  have ba : hits ⊆ l := fun i h => ((p.2 i).mp h).2.2
  have card : l.length=hits.length :=
    Nat.le_antisymm (u.1.length_le_of_subset ab) (p.1.length_le_of_subset ba)
  refine ⟨d,k,v.1,?_,by omega,by omega,g⟩
  intro i
  rw [v.2]
  exact ⟨fun h => h.2.2,fun h => ⟨(u.2 i h.1).1,(u.2 i h.1).2.1,h⟩⟩

end LangtonsAnt.Basin.Lagoon
