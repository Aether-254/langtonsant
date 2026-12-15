import AtollFloor
import GulfProof

/-!
# Five incident whites, with both extras on the lower row

The sparse cycle leaves this case open. The finite proof uses the
ordered two-path decomposition and square tests in Gulf.
-/
namespace LangtonsAnt.OddTransit.Atoll
open TwoCellDiagonal Comet Comet.Node Gulf
open Ray (Roster)
variable {P : Nat} {r : Nat → Bool} {t : Int}

theorem floor_blocked (L : Roster P r t) (H : Roster P r (t+2))
    (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1)
    (he : (L.extra true).length=2) (hm : L.matched true=2) (ha : L.align=false)
    (hf : (H.extra false).length=0) (hn : H.matched false=1) : False := by
  obtain ⟨A,lo,hi,hs⟩ := Comet.some_scene L H h hz (by omega)
  have ht := Tide.low_correct L H A hs
  rw [he] at ht
  have hz' : A.z=(false,false) := by
    generalize A.z=z at *
    rcases z with ⟨_|_,_|_⟩ <;> first | rfl | contradiction
  obtain ⟨l,u,g⟩ := A.flow.draw
  obtain ⟨p,hw⟩ := Shore.floor_pool L H A lo hi g hm hn
  have ht : Shore.scan (Gulf.allow A.z L.align) (Shore.pool false p) []
      (Shore.pool false p).length=true := by
    rw [hz',ha,show (Shore.pool false p).length=5 by cases p <;> rfl]
    exact floor_checked p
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
  simp [Gulf.allow,A.gulf_path hk _ hup,A.gulf_path hk _ hdown,A.accept hk g h₁,h₂]

end LangtonsAnt.OddTransit.Atoll
