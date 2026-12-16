import BasinLoopUpper

/-!
# The earlier eastern query in the upper sign

Before the eight-step return starts, the first visit to its inner
site must already have gone east. This supplies a compulsory point
in the third column despite the fact that the return itself never
leaves the first two columns.
-/
namespace LangtonsAnt.Basin.Loop
open Grid Cape

variable {s : State} {i k : Nat} {X y : Int}

theorem Upper.earlier (u : Upper s X y k) (e : Single s true X y)
    (hl : ¬At s true (X+1) (y-1)) : ∃ j, j<k ∧ Pose s j (X+2) (-(y+1)) := by
  have p := pin e u.hit
  have hs := e.edge.side
  obtain ⟨i,hi,hi',hp,hw⟩ := virgin (by omega) (fun a h => e.edge.blank a (by omega)) u.inner
  have h₀ : i≠k+1 := by intro hh;rw [hh,u.reads.1] at hw;contradiction
  have h₁ : (run s (i-1)).pos≠(X+1,-y) := by
    intro hh
    have := head_early e p hl (j:=i-1) hh
    omega
  have hh := (Gap.came s hi').symm.trans hp
  have ha := e.origin
  have hb := axisParity_run s i
  unfold Pose at hp
  rw [axisParity,hp] at hb
  have hd : (run s i).dir=.north := by
    cases h : (run s i).dir <;>
      simp [h,Cone.Mark,axisParity,weight,sign,Direction.horizontal,move,
        Prod.ext_iff] at ha hb hh h₁ ⊢ <;> omega
  have hu : (run s (i+1)).pos=(X+2,-(y+1)) := by
    simpa [move,turn,Direction.right,Int.add_assoc] using stride hp hd hw
  have hh₀ : i+1≠k+1 := by
    intro ht
    rw [ht,show (run s (k+1)).pos=_ from u.inner,Prod.mk.injEq] at hu
    omega
  have hh₁ : i+1≠k := by
    intro ht
    rw [ht,show (run s k).pos=_ from u.origin,Prod.mk.injEq] at hu
    omega
  exact ⟨i+1,by omega,hu⟩

end LangtonsAnt.Basin.Loop
