import PelagicExtra
import PelagicPressure

/-! # Eleven units at any small seam, without specializing the winding -/
namespace LangtonsAnt.OddTransit.Pelagic
open TwoCellDiagonal Comet Comet.Node Gulf
open Ray (Roster)
variable {P : Nat} {r : Nat → Bool} {t : Int}

theorem five_general (L : Roster P r t) (H : Roster P r (t+2))
    (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1)
    (he : (L.extra true).length + (H.extra false).length=2)
    (hm : L.matched true=1) (hn : H.matched false=2)
    (hl : (L.extra true).length≤1) : False := by
  by_cases hf : ((L.extra true).length=0 ∧ L.align=false) ∨ (L.extra true).length=1
  · exact Gulf.five L H h hz hk he hm hn hf
  have ha : L.align=true := by cases e : L.align <;> grind
  have hl : (L.extra true).length=0 := by omega
  obtain ⟨A,lo,hi,hw⟩ := Comet.some_scene L H h hz he
  have ht := Tide.low_correct L H A hw
  rw [hl] at ht
  have hze : A.z=(true,true) := by
    generalize A.z=z at *
    rcases z with ⟨_|_,_|_⟩ <;> first | rfl | contradiction
  have hs : ∀ p : Bool, safe A.z L.align p=true := by rw [hze,ha];exact checked_aligned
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

set_option synthInstance.maxSize 1024 in
theorem deficit : ∀ e f m n : Fin 3, ∀ z w : Bool,
    26 ≤ Ray.fee e m z + Ray.fee f n w →
    16 ≤ Tide.fee e m z + Tide.fee f n w →
    fee true e m z + fee false f n w < 11 →
    (f.val=0 ∧ n.val=2 ∧ w=false ∧ e.val+m.val≤3) ∨
    (e.val=1 ∧ f.val=0 ∧ m.val=1 ∧ n.val=2 ∧ w=true) ∨
    (e.val+f.val=2 ∧ m.val=1 ∧ n.val=2 ∧ e.val≤1) := by decide +kernel

theorem revenue (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1)
    (L : Roster P r t) (H : Roster P r (t+2)) :
    11 ≤ cost L true + cost H false := by
  have hr := Ray.revenue Comet.checked h hz hk L H
  have ht := Tide.revenue Tide.checked h hz hk L H
  apply Classical.byContradiction
  intro hc
  unfold cost at hc
  have hl := range true (L.extra true).length (L.matched true) L.align
  have hh := range false (H.extra false).length (H.matched false) H.align
  simp only [Bool.false_eq_true,↓reduceIte] at hl hh
  have elo : (L.extra true).length < 3 := by omega
  have ehi : (H.extra false).length < 3 := by omega
  have hu := L.limit true
  have hd' := H.limit false
  have bad := deficit ⟨_,elo⟩ ⟨_,ehi⟩ ⟨_,Nat.lt_succ_of_le hu⟩ ⟨_,Nat.lt_succ_of_le hd'⟩
    L.align H.align hr ht (Nat.lt_of_not_ge hc)
  rcases bad with ⟨f,n,w,hw⟩|⟨e,f,m,n,w⟩|⟨he,hm,hn,ho⟩
  · have hp := (pressure h hz hk H (s:=false) f n w).1
    simp only [Light.neighbor,Bool.false_eq_true,↓reduceIte,Bool.not_false,
      show t+2-2=t by omega,L.charge] at hp
    change (L.extra true).length+L.matched true≤3 at hw
    omega
  · exact one_spare h hz hk L H e f m n w
  · exact five_general L H h hz hk he hm hn ho

end LangtonsAnt.OddTransit.Pelagic
