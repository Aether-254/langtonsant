import ShoreGrid
import CometSeam

/-! # Identifying both single-spare paths and their matched labels -/
namespace LangtonsAnt.OddTransit.Shore
open Comet Comet.Node Ray TwoCellDiagonal
variable {P : Nat} {r : Nat → Bool} {t : Int}
variable (L : Roster P r t) (H : Roster P r (t+2))

theorem oriented (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hl : (L.extra true).length=1) (hh : (H.extra false).length=1) :
    ∃ A : Scene P r t, A.lo=L.toCore ∧ A.hi=H.toCore ∧ A.z=orient ∧
      A.p.i ∈ L.extra true ∧ A.q.i ∈ H.extra false := by
  have hz : layer (wordDrift P r) = 0 := by rw [hd];rfl
  obtain ⟨A,lo,hi,he⟩ := some_scene L H h hz (by omega)
  obtain ⟨i,ei⟩ := List.length_eq_one_iff.mp hl
  obtain ⟨j,ej⟩ := List.length_eq_one_iff.mp hh
  rw [ei,ej] at he
  simp at he
  have hp : A.p.i ∈ L.extra true := by simp [ei,he]
  have hq : A.q.i ∈ H.extra false := by simp [ej,he]
  have ep := A.p.active
  have eq := A.q.active
  rw [L.directs hp] at ep
  rw [H.directs hq] at eq
  exact ⟨A,lo,hi,by cases e : A.p.z <;> cases f : A.q.z <;> simp [orient,Scene.z,e,f] at ep eq ⊢,
    hp,hq⟩

theorem live (A : Scene P r t) (lo : A.lo=L.toCore) (hi : A.hi=H.toCore)
    {l u : List Node} (g : A.flow.Draw l u) (x : Node) :
    x ∈ l++u ↔ (beta r L.wu=true ∧ x=a) ∨ (beta r L.wd=true ∧ x=b) ∨
      (beta r H.wd=false ∧ x=c) ∨ (beta r H.wu=false ∧ x=d) ∨ x=zeta ∨ x=eta := by
  by_cases hw : x∈whites
  · rw [A.occurs g hw]
    simp [whites] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [Scene.source,Scene.phase,Scene.z,lo,hi,high,A.p.active,A.q.active]
  · exact iff_of_false (fun h => hw (g.white h)) (by
      intro h;apply hw
      simp [whites]
      grind)

theorem one_vote (q : Roster P r t) (s : Bool) (h : q.matched s=1) :
    ∃ x : Bool, (beta r q.wu=s ↔ x=true) ∧ (beta r q.wd=s ↔ x=false) := by
  unfold Roster.matched at h
  split at h <;> split at h <;> first | contradiction | exact ⟨true,by grind⟩ | exact ⟨false,by grind⟩

theorem ceiling_pool (A : Scene P r t) (lo : A.lo=L.toCore) (hi : A.hi=H.toCore)
    {l u : List Node} (g : A.flow.Draw l u)
    (hm : L.matched true=1) (hn : H.matched false=2) :
    ∃ y, ∀ i, i∈l++u ↔ i∈pool true y := by
  obtain ⟨y,ha,hb⟩ := one_vote L true hm
  obtain ⟨hc,hd⟩ := (H.both false).mp hn
  refine ⟨y,?_⟩
  intro i
  rw [live L H A lo hi g]
  cases y <;> simp [pool,ha,hb,hc,hd]

theorem floor_pool (A : Scene P r t) (lo : A.lo=L.toCore) (hi : A.hi=H.toCore)
    {l u : List Node} (g : A.flow.Draw l u)
    (hm : L.matched true=2) (hn : H.matched false=1) :
    ∃ y, ∀ i, i∈l++u ↔ i∈pool false y := by
  obtain ⟨y,ha,hb⟩ := one_vote H false hn
  obtain ⟨hc,hd⟩ := (L.both true).mp hm
  refine ⟨!y,?_⟩
  intro i
  rw [live L H A lo hi g]
  cases y <;> simp [pool,ha,hb,hc,hd]

end LangtonsAnt.OddTransit.Shore
