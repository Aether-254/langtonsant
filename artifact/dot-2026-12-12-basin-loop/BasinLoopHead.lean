import BasinLoopPath

/-!
# Upper sign: the eastern top is fresh

Unlike the lower case, the upper signed contact is reached from
below. To be the first visit to its eastern neighbor, an entrance
from further east would have to turn into the forbidden row above.
The alternative entry follows the unique occupied upper corner.
-/
namespace LangtonsAnt.Basin.Loop
open Grid Cape

variable {s : State} {X y : Int} {i j k : Nat}

theorem head_from (e : Single s true X y)
    (hl : ¬At s true (X+1) (y-1)) (hj : 0<j)
    (hp : Pose s j (X+1) (-y)) (hw : readColor s j=false) :
    Pose s (j-1) X (-y) := by
  have h₀ := (Gap.came s hj).symm.trans hp
  have h₁ : (run s (j+1)).pos≠(X+1,-(y-1)) := fun hh => hl ⟨_,hh⟩
  have h₂ := e.origin
  have h₃ := axisParity_run s j
  unfold Pose at hp ⊢
  rw [axisParity,hp] at h₃
  have h₄ := stride hp (Eq.refl _) hw
  rw [h₄] at h₁
  cases hd : (run s j).dir <;>
    simp [hd,Cone.Mark,axisParity,weight,sign,Direction.horizontal,turn,Direction.right,
      move,Prod.ext_iff] at h₀ h₁ h₂ h₃ ⊢ <;> omega

theorem head_early (e : Single s true X y) (p : Pin s true X y i)
    (hl : ¬At s true (X+1) (y-1)) (hj : Pose s j (X+1) (-y)) : i+1≤j := by
  have := e.edge.side
  obtain ⟨n,hn,hn',ha,hb⟩ := virgin (by omega) (fun a h => e.edge.blank a (by omega)) hj
  have := p.once _ _ (head_from e hl hn' ha hb) p.here
  omega

theorem head_white (e : Single s true X y) (p : Pin s true X y i)
    (hl : ¬At s true (X+1) (y-1)) : readColor s (i+1)=false := by
  have := e.edge.side
  have hp : Pose s (i+1) (X+1) (-y) := p.east
  obtain ⟨n,hn,_,ha,hb⟩ := virgin (by omega) (fun a h => e.edge.blank a (by omega)) hp
  have := head_early e p hl ha
  rwa [show i+1=n by omega]

theorem upper_origin (e : Single s true X y) (p : Pin s true X y (k+3))
    (hl : ¬At s true (X+1) (y-1)) : readColor s (k+1)=true ∧
    Pose s k (X+1) (-(y+2)) := by
  have h₁ : Pose s (k+1) (X+1) (-(y+1)) := p.back
  have h₂ : Pose s (k+2) (X+1-1) (-(y+1)) := by rw [show X+1-1=X by omega];exact p.upper
  rcases west (by omega) h₁ h₂ with ⟨_,h⟩|h
  · rw [show -(y+1)+1= -y by omega] at h
    have := head_early e p hl h
    omega
  rwa [show -(y+1)-1= -(y+2) by omega] at h

end LangtonsAnt.Basin.Loop
