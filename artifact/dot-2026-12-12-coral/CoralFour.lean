import CoralDraw

/-! # A two-lane exception on the oriented four-white diagram -/
namespace LangtonsAnt.OddTransit.Coral
open TwoCellDiagonal Spark Spark.Node
open Ray (Roster)
variable {P : Nat} {r : Nat → Bool} {t : Int}

private theorem shrink {k x y : Int} (h : k ∣ x) (e : x=y) : k ∣ y := e ▸ h

private theorem first (A : Scene P r t) (hk : 2 ≤ (wordDrift P r).1)
    (hz : A.z=true) (g : A.flow.Draw [] [b,zeta,d,a]) : False := by
  have x : A.link zeta d := g.sound (e:=(zeta,d)) (by decide)
  have y : A.link d a := g.sound (e:=(d,a)) (by decide)
  have z : A.link a C := g.sound (e:=(a,C)) (by decide)
  exact A.gulf_square hk x y z (by intro q; cases q) (by simp [lit,high,hz])

private theorem second (A : Scene P r t) (hk : 3 ≤ (wordDrift P r).1)
    (hz : A.z=true) (g : A.flow.Draw [zeta,d,b] [a])
    (ha : (A.meter (by omega)).Aligned) : False := by
  have h2 : 2 ≤ (wordDrift P r).1 := by omega
  have x := (A.projection h2 (x:=U) (y:=zeta) (g.sound (e:=(U,zeta)) (by decide))).1
  have y := (A.projection h2 (x:=zeta) (y:=d) (g.sound (e:=(zeta,d)) (by decide))).1
  have z := (A.projection h2 (x:=d) (y:=b) (g.sound (e:=(d,b)) (by decide))).1
  have q := (A.from_white h2 (x:=b) (by decide) (by decide)).1
  unfold Meter.Aligned at ha
  rw [ite_eq_left (show (A.meter h2).z=true from hz)] at ha
  have h := Int.dvd_sub ha (Int.dvd_add x (Int.dvd_add y (Int.dvd_add z q)))
  simp only [Scene.meter,dx,high,hz,mate,↓reduceIte,Bool.false_eq_true] at h
  have he : (wordDrift P r).1 ∣ 2 := by
    exact shrink h (by omega)
  have := Int.le_of_dvd (by decide) he
  omega

theorem four (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 3 ≤ (wordDrift P r).1)
    (L : Roster P r t) (H : Roster P r (t+2))
    (he : (L.extra true).length=0) (hf : (H.extra false).length=1)
    (hm : L.matched true=2) (hn : H.matched false=1) (ha : L.align=true) : False := by
  have h2 : 2 ≤ (wordDrift P r).1 := by omega
  obtain ⟨i,ei⟩ := List.length_eq_one_iff.mp hf
  have em := List.length_eq_zero_iff.mp he
  have hi : i ∈ H.extra false := by simp [ei]
  obtain ⟨mi,_,_,ni,nj,bi⟩ := H.eligible hi
  let A : Scene P r t := ⟨h,hz,L.odd,L.toCore,H.toCore,true,i,mi,H.white hi,bi,⟨ni,nj⟩,
    Spark.core_shields (L.face em) i,H.shields ei⟩
  have hal : (A.meter h2).Aligned ↔ true=true := by
    have e : (L.align=true) ↔ (true=true) := by simp [ha]
    apply Iff.trans _ e
    simp only [Meter.Aligned,Scene.meter,A,↓reduceIte,Scene.phase,Roster.align,decide_eq_true_eq]
    exact offset_iff _ _ _ _
  obtain ⟨l,u,g⟩ := A.flow.draw
  obtain ⟨p,pd,pc⟩ := Shore.one_vote H false hn
  obtain ⟨pa,pb⟩ := (L.both true).mp hm
  have la := (A.occurs g (x:=a) (by decide)).mpr pa
  have lb := (A.occurs g (x:=b) (by decide)).mpr pb
  have lc : c ∈ l++u ↔ p=false := (A.occurs g (x:=c) (by decide)).trans pc
  have ld : d ∈ l++u ↔ p=true := (A.occurs g (x:=d) (by decide)).trans pd
  have le := (A.occurs g (x:=zeta) (by decide)).mpr A.active
  suffices hp : pattern l u by
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact first A h2 rfl g
    · exact second A hk rfl g (hal.mpr rfl)
  refine survivor (p:=!p) ?_ g.nodup (A.accept h2 g hal)
  intro x
  constructor
  · intro hx
    have hw := g.white hx
    simp only [whites,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl
    · simp [active]
    · simp [active]
    · simp [active,lc.mp hx]
    · simp [active,ld.mp hx]
    · simp [active]
  · cases p <;> simp [active] <;> grind

end LangtonsAnt.OddTransit.Coral
