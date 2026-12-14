import GulfUpper
import GulfYes
import GulfNo
import TideSeam

/-! # Soundness of the five-white filter for arbitrary positive multi-lane drifts -/
namespace LangtonsAnt.OddTransit
open TwoCellDiagonal Comet Comet.Node
open Ray (Roster)
variable {P : Nat} {r : Nat → Bool} {t : Int}

theorem Comet.Scene.gulf_path (A : Scene P r t) (hk : 2 ≤ (wordDrift P r).1) (xs : List Node) (ha : ∀ e ∈ arcs xs, A.link e.1 e.2) :
    squareOK A.z xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      cases ys with
      | nil => rfl
      | cons z zs =>
        cases zs with
        | nil => rfl
        | cons u us =>
          rw [squareOK]
          refine Bool.and_eq_true_iff.mpr ⟨?_,ih (fun e he => ha e (List.mem_cons_of_mem _ he))⟩
          by_cases he : high A.z y = high A.z z
          · simp [he]
          have hh := A.gulf_square hk (x:=x) (y:=y) (z:=z) (u:=u)
            (ha (x,y) (by simp [arcs])) (ha (y,z) (by simp [arcs]))
            (ha (z,u) (by simp [arcs])) he
          simp [hh]


namespace Gulf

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


theorem five (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1)
    (he : (L.extra true).length + (H.extra false).length=2)
    (hm : L.matched true=1) (hn : H.matched false=2)
    (ho : ((L.extra true).length=0 ∧ L.align=false) ∨ (L.extra true).length=1) : False := by
  have hf : ∃ A : Scene P r t, A.lo=L.toCore ∧ A.hi=H.toCore ∧
      ∀ p : Bool, safe A.z L.align p=true := by
    rcases ho with ⟨hl,ha⟩|hl
    · obtain ⟨A,lo,hi,hs⟩ := Comet.some_scene L H h hz he
      have hw := Tide.low_correct L H A hs
      rw [hl] at hw
      have he : A.z=(true,true) := by
        generalize A.z=z at *
        rcases z with ⟨_|_,_|_⟩ <;> first | rfl | contradiction
      exact ⟨A,lo,hi,by rw [he,ha];exact checked_both_above⟩
    · obtain ⟨A,lo,hi,hz,_⟩ := oriented L H h hz hl (by omega)
      exact ⟨A,lo,hi,by
        rw [hz]
        cases L.align
        · exact checked_false
        · exact checked_true⟩
  obtain ⟨A,lo,hi,hs⟩ := hf
  obtain ⟨l,u,g⟩ := A.flow.draw
  obtain ⟨p,hw⟩ := Shore.ceiling_pool L H A lo hi g hm hn
  have ht : Shore.scan (allow A.z L.align) (Shore.pool true p) []
      (Shore.pool true p).length=true := by
    have he : (Shore.pool true p).length=5 := by cases p <;> rfl
    rw [he]
    exact hs p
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
  simp [allow,A.gulf_path hk _ hup,A.gulf_path hk _ hdown,A.accept hk g h₁,h₂]

end Gulf
end LangtonsAnt.OddTransit
