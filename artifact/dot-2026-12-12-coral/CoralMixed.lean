import CoralDebt
import CoralFour

/-! # The mixed five-white seam for arbitrary positive winding -/
namespace LangtonsAnt.OddTransit.Coral
open TwoCellDiagonal Comet Comet.Node
open Ray (Roster)
variable {P : Nat} {r : Nat → Bool} {t : Int}
variable (L : Roster P r t) (H : Roster P r (t+2))

private theorem oriented (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hl : (L.extra true).length=1) (hh : (H.extra false).length=1) :
    ∃ A : Scene P r t, A.lo=L.toCore ∧ A.hi=H.toCore ∧ A.z=Shore.orient ∧
      A.p.i ∈ L.extra true ∧ A.q.i ∈ H.extra false := by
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
  exact ⟨A,lo,hi,by cases e : A.p.z <;> cases f : A.q.z <;> simp [Shore.orient,Scene.z,e,f] at ep eq ⊢,
    hp,hq⟩


theorem five (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 2 ≤ (wordDrift P r).1)
    (he : (L.extra true).length=1) (hf : (H.extra false).length=1)
    (hm : L.matched true=2) (hn : H.matched false=1) (ha : L.align=false) : False := by
  obtain ⟨A,lo,hi,hz',_,_⟩ := oriented L H h hz he hf
  obtain ⟨l,u,g⟩ := A.flow.draw
  obtain ⟨p,hw⟩ := Shore.floor_pool L H A lo hi g hm hn
  have ht : Shore.scan unclassified (Shore.pool false p) []
      (Shore.pool false p).length=true := by
    rw [show (Shore.pool false p).length=5 by cases p <;> rfl]
    exact floor_checked p
  have h₃ : ¬ (l=[eta,d,b] ∧ u=[a,zeta]) := by
    rintro ⟨rfl,rfl⟩
    exact debt A hk hz' g
  refine Shore.impossible ht hw (by cases p <;> decide) g.nodup ?_
  have hup : ∀ e ∈ arcs (path false l), A.link e.1 e.2 :=
    fun e he => g.sound (List.mem_append_left _ he)
  have hdown : ∀ e ∈ arcs (path true u), A.link e.1 e.2 :=
    fun e he => g.sound (List.mem_append_right _ he)
  have h₁ : (A.meter hk).Aligned ↔ L.align=true := by
    simp only [Meter.Aligned,Scene.meter,Scene.phase,lo,Roster.align,decide_eq_true_eq]
    exact Spark.offset_iff _ _ _ _
  have h₂ : ¬((b,V)∈edges l u ∧ (d,C)∈edges l u) :=
    fun ⟨h,g'⟩ => A.gulf_returns hk (g.sound h) (g.sound g')
  unfold unclassified
  rw [←hz',←ha]
  simp [Gulf.allow,A.gulf_path hk _ hup,A.gulf_path hk _ hdown,A.accept hk g h₁,h₂,h₃]

end LangtonsAnt.OddTransit.Coral
