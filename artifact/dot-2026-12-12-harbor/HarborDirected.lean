import HarborCorner

/-! # A directed exclusion with one spare white below -/
namespace LangtonsAnt.OddTransit.Harbor
open TwoCellDiagonal
open Ray (Roster)
open Spark Spark.Node
variable {P : Nat} {r : Nat → Bool} {t : Int}

private theorem choose (q : Roster P r t) (h : q.matched true = 1) :
    ∃ p : Bool, (beta r q.wu=true ↔ p=true) ∧ (beta r q.wd=true ↔ p=false) := by
  cases h₁ : beta r q.wu <;> cases h₂ : beta r q.wd <;>
    simp [Roster.matched,h₁,h₂] at h ⊢

theorem one_spare (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (L : Roster P r t) (H : Roster P r (t+2))
    (he : (L.extra true).length=1) (hf : (H.extra false).length=0)
    (hm : L.matched true=1) (hn : H.matched false=2) (hw : H.align=true) : False := by
  have hz : layer (wordDrift P r) = 0 := by rw [hd];rfl
  have hk : 2 ≤ (wordDrift P r).1 := by rw [hd];exact Int.le_refl _
  obtain ⟨i,ei⟩ := List.length_eq_one_iff.mp he
  have em := List.length_eq_zero_iff.mp hf
  have hi : i ∈ L.extra true := by simp [ei]
  obtain ⟨mi,_,_,ni,nj,bi⟩ := L.eligible hi
  let A : Scene P r t := ⟨h,hz,L.odd,L.toCore,H.toCore,false,i,mi,L.white hi,bi,⟨ni,nj⟩,
    L.shields ei,Spark.core_shields (H.face em) i⟩
  have hal : (A.meter hk).Aligned ↔ true=true := by
    have e : (H.align=true) ↔ (true=true) := by simp [hw]
    apply Iff.trans _ e
    simp only [Meter.Aligned,Scene.meter,A,Bool.false_eq_true,↓reduceIte,Scene.phase,
      Roster.align,decide_eq_true_eq]
    exact offset_iff _ _ _ _
  obtain ⟨l,u,g⟩ := A.flow.draw
  obtain ⟨p,pa,pb⟩ := choose L hm
  obtain ⟨pd,pc⟩ := (H.both false).mp hn
  have la : a ∈ l++u ↔ p=true := (A.occurs g (x:=a) (by decide)).trans pa
  have lb : b ∈ l++u ↔ p=false := (A.occurs g (x:=b) (by decide)).trans pb
  have lc := (A.occurs g (x:=c) (by decide)).mpr pc
  have ld := (A.occurs g (x:=d) (by decide)).mpr pd
  have le := (A.occurs g (x:=zeta) (by decide)).mpr A.active
  apply A.directed hd rfl g
  refine survivor (p:=p) ?_ g.nodup (A.accept hk g hal)
  intro x
  constructor
  · intro hx
    have hw := g.white hx
    simp only [whites,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl
    · simp [active,la.mp hx]
    · simp [active,lb.mp hx]
    · simp [active]
    · simp [active]
    · simp [active]
  · cases p <;> simp [active] <;> grind

end LangtonsAnt.OddTransit.Harbor
