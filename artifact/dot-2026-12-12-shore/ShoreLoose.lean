import ShoreBlocked

/-! # The two-spare, no-matched case

Both strands have two links. The spare reads together lie just eight
score units after the two source transits. On the other hand each
spare is at least eight units after the transit in its own lane.
-/
namespace LangtonsAnt.OddTransit.Shore
open Comet Comet.Node Ray TwoCellDiagonal
open Light (score)
variable {P : Nat} {r : Nat → Bool} {t : Int}

private theorem other {i j k : Nat} (hd : wordDrift P r = (2,-2))
    (hx : Light.lane P r i ≠ Light.lane P r k)
    (hy : Light.lane P r j ≠ Light.lane P r k) :
    Light.lane P r i = Light.lane P r j := by
  simp only [Light.lane,hd] at *
  omega

private theorem unequal (q : Roster P r t) (hd : wordDrift P r = (2,-2))
    (ha : q.align=true) : Light.lane P r q.up ≠ Light.lane P r q.down := by
  simp only [Roster.align,decide_eq_true_eq] at ha
  rw [ha]
  exact Light.turn_right_ne (by rw [hd];exact Int.le_refl _) _

private theorem score_sum (hd : wordDrift P r = (2,-2)) (A : Scene P r t)
    (hz : A.z=orient) {x y : Node} (hx : A.link x zeta) (hy : A.link y eta) :
    score P r (A.phase zeta) + score P r (A.phase eta) =
      score P r (A.phase x) + score P r (A.phase y) + 8 := by
  have hk : 2 ≤ (wordDrift P r).1 := by rw [hd];exact Int.le_refl _
  have h₁ := (A.projection hk hx).2
  have h₂ := (A.projection hk hy).2
  simp [Scene.meter,hz,orient,dx,high,hd] at h₁ h₂
  omega

variable (L : Roster P r t) (H : Roster P r (t+2))

theorem loose_blocked (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hl : (L.extra true).length=1) (hh : (H.extra false).length=1)
    (hm : L.matched true=0) (hn : H.matched false=0)
    (hal : L.align=true) (hah : H.align=true) : False := by
  obtain ⟨A,lo,hi,hz,hp,hq⟩ := oriented L H h hd hl hh
  obtain ⟨l,u,g⟩ := A.flow.draw
  have nl := unequal L hd hal
  have nh := unequal H hd hah
  rcases singleton_paths L H hd A lo hi hz hm hn g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hu : A.link U zeta := g.sound (e:=(U,zeta)) (by simp [edges,path,start,arcs])
    have hv : A.link zeta V := g.sound (e:=(zeta,V)) (by simp [edges,path,finish,arcs])
    have hc : A.link D eta := g.sound (e:=(D,eta)) (by simp [edges,path,start,arcs])
    have hf : A.link eta C := g.sound (e:=(eta,C)) (by simp [edges,path,finish,arcs])
    have hs := score_sum hd A hz hu hc
    have h₁ := A.paired_link hd hu hv (by rw [hz];decide)
    have h₂ := A.paired_link hd hc hf (by rw [hz];decide)
    have h₃ := A.toggle hd hu
    have h₄ := A.toggle hd hc
    simp only [Scene.phase,lo,hi] at hs h₁ h₂ h₃ h₄
    have := extra_gap L h hd hp L.down_mem L.down_black (other hd (Ne.symm h₃) (Ne.symm nl))
    have := extra_gap H h hd hq H.up_mem H.up_black (other hd (Ne.symm h₄) nh)
    omega
  · have hu : A.link U eta := g.sound (e:=(U,eta)) (by simp [edges,path,start,arcs])
    have hv : A.link eta V := g.sound (e:=(eta,V)) (by simp [edges,path,finish,arcs])
    have hc : A.link D zeta := g.sound (e:=(D,zeta)) (by simp [edges,path,start,arcs])
    have hf : A.link zeta C := g.sound (e:=(zeta,C)) (by simp [edges,path,finish,arcs])
    have hs := score_sum hd A hz hc hu
    have h₃ := A.toggle hd hf
    have h₄ := A.toggle hd hv
    simp only [Scene.phase,lo,hi] at hs h₃ h₄
    have := extra_gap L h hd hp L.up_mem L.up_black (other hd h₃ nl)
    have := extra_gap H h hd hq H.down_mem H.down_black (other hd h₄ (Ne.symm nh))
    omega

end LangtonsAnt.OddTransit.Shore
