import CometBridge
import RayFees

/-!
# Excluding a fully occupied six-slot seam

The two extra white phases need not be in different rows. The lower
through lanes cannot be nonaligned once both pairs of matched whites
and both extra phases enter this seam.
-/
namespace LangtonsAnt.OddTransit.Comet
open TwoCellDiagonal
open Ray (Roster)
open Light (lane right)
variable {P : Nat} {r : Nat → Bool} {t : Int}

def Checked := ∀ z : Mode, scan z [] 6 = true

theorem Scene.excluded (A : Scene P r t) (ok : Checked)
    (lp : beta r A.lo.wu=true ∧ beta r A.lo.wd=true)
    (hp : beta r A.hi.wu=false ∧ beta r A.hi.wd=false)
    (hk : 2 ≤ (wordDrift P r).1) (hn : lane P r A.lo.up ≠ right P r (lane P r A.lo.down)) :
    False := by
  have hal : (A.meter hk).Aligned ↔ false=true := by
    simp only [Meter.Aligned,Scene.meter]
    rw [Spark.offset_iff]
    simp [Scene.phase,hn]
  obtain ⟨l,u,g⟩ := A.flow.draw
  refine impossible (ok _) g.white g.nodup ?_ (A.accept hk g hal)
  intro x hx
  exact (A.occurs g hx).mpr (A.all lp hp x hx)

variable (L : Roster P r t) (H : Roster P r (t+2))

theorem spare {i : Nat} (hi : i ∈ L.extra true ++ H.extra false) :
    ∃ x : Spare P r t L.toCore H.toCore, x.i=i := by
  rcases List.mem_append.mp hi with hi|hi
  · obtain ⟨hm,_,_,h₁,h₂,hb⟩ := L.eligible hi
    exact ⟨⟨i,false,hm,L.white hi,hb,⟨h₁,h₂⟩⟩,rfl⟩
  · obtain ⟨hm,_,_,h₁,h₂,hb⟩ := H.eligible hi
    exact ⟨⟨i,true,hm,H.white hi,hb,⟨h₁,h₂⟩⟩,rfl⟩

theorem spare_nodup : (L.extra true ++ H.extra false).Nodup := by
  refine List.nodup_append.mpr ⟨(List.nodup_range.filter _).filter _,
    (List.nodup_range.filter _).filter _,?_⟩
  intro i hi j hj e
  subst j
  have := L.directs hi
  rw [H.directs hj] at this;contradiction

/-- Assemble the physical seam regardless of which matched whites point into it. -/
theorem some_scene (h : ConsistentWord P r)
    (hz : layer (wordDrift P r) = 0)
    (he : (L.extra true).length + (H.extra false).length=2) :
    ∃ A : Scene P r t, A.lo=L.toCore ∧ A.hi=H.toCore ∧
      L.extra true ++ H.extra false = [A.p.i,A.q.i] := by
  have hs : ∃ i j, L.extra true ++ H.extra false = [i,j] := by
    have hm : (L.extra true ++ H.extra false).length=2 := by rw [List.length_append];exact he
    generalize L.extra true ++ H.extra false = l at *
    cases l with
    | nil => contradiction
    | cons i k =>
      obtain ⟨j,hj⟩ := List.length_eq_one_iff.mp (by simpa using hm : k.length=1)
      exact ⟨i,j,by rw [hj]⟩
  obtain ⟨i,j,f⟩ := hs
  obtain ⟨p,pi⟩ := spare L H (i:=i) (by simp [f])
  obtain ⟨q,qj⟩ := spare L H (i:=j) (by simp [f])
  have sep := spare_nodup L H
  rw [f] at sep
  have hlc : shield L.toCore p.i q.i true := by
    intro n hn hc
    have hne (h' : n ∈ L.extra true) : n=p.i ∨ n=q.i := by
      have he' : n ∈ L.extra true ++ H.extra false := List.mem_append_left _ h'
      simpa [f,pi,qj] using he'
    exact (L.touch hn hc).imp id (Or.imp id (Or.imp id (Or.imp id hne)))
  have hhc : shield H.toCore p.i q.i false := by
    intro n hn hc
    have hne (h' : n ∈ H.extra false) : n=p.i ∨ n=q.i := by
      have he' : n ∈ L.extra true ++ H.extra false := List.mem_append_right _ h'
      simpa [f,pi,qj] using he'
    exact (H.touch hn hc).imp id (Or.imp id (Or.imp id (Or.imp id hne)))
  let A : Scene P r t := ⟨h,hz,L.odd,L.toCore,H.toCore,p,q,
    by rw [pi,qj];simpa using sep,hlc,hhc⟩
  refine ⟨A,rfl,rfl,?_⟩
  change _=[p.i,q.i]
  rw [pi,qj,f]

theorem two_spares (ok : Checked) (h : ConsistentWord P r)
    (hz : layer (wordDrift P r) = 0) (hk : 2 ≤ (wordDrift P r).1)
    (he : (L.extra true).length + (H.extra false).length=2)
    (hl : L.matched true=2) (hu : H.matched false=2) (ha : L.align=false) :
    False := by
  obtain ⟨A,lo,hi,_⟩ := some_scene L H h hz he
  refine A.excluded ok ?_ ?_ hk ?_
  · rw [lo];exact (L.both _).mp hl
  · rw [hi];exact (H.both _).mp hu
  · rw [lo];exact of_decide_eq_false ha

end LangtonsAnt.OddTransit.Comet
