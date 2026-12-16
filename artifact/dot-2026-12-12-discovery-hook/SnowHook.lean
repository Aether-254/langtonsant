import SnowHookRewind

/-!
# A prescribed single-revisit family

Balance the arms while reserving an initial four-query hook.
If D≥7 then the larger half k is at least two, as required to
guarantee that opening. The rewind removes exactly one mark.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin.Hook
open Survey

def OneReturn (B V : Nat) : Prop :=
  ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧ reach f.toState (V+1)=V ∧
    (run f.toState 4).pos=f.pos ∧ readColor f.toState 0=false ∧ readColor f.toState 4=true

variable {B V D a : Nat}

theorem rewind (h : ∃ s : Trace, s.n=V ∧ s.cost=B+1 ∧ Starts s) :
    OneReturn B V := by
  obtain ⟨s,rfl,hb,hs⟩ := h
  obtain ⟨hd,he⟩ := hs.count
  exact ⟨prior s,hd,by omega,hs.volume,hs.duplicate⟩

private theorem next_sq (k : Nat) : (k+1)*(k+1)=k*k+2*k+1 := by
  rw [Nat.mul_succ,Nat.succ_mul]
  omega

theorem mixed (ha : 3≤a) (h : a*a≤2*(B+1)) :
    OneReturn B (2*(B+1)+2*a+1) := by
  let k := a/2
  have hp : a=2*k ∨ a=2*k+1 := by unfold k;omega
  rcases hp with he|he
  · rw [he,double_sq] at h
    rw [show a=k+k by omega]
    exact rewind (odd_start (by omega) (by omega))
  · rw [he,plus_sq] at h
    rw [show a=k+1+k by omega]
    exact rewind (odd_start (by omega) (by rw [next_sq];omega))

theorem equal (ha : 4≤a) (h : a*a≤2*(B+1)+a) :
    OneReturn B (2*(B+1)+2*a) := by
  let k := a/2
  have hp : a=2*k ∨ a=2*k+1 := by unfold k;omega
  rcases hp with he|he
  · rw [he,double_sq] at h
    rw [show a=k+k by omega]
    exact rewind (even_start (by omega) (by omega))
  · rw [he,plus_sq] at h
    rw [show a=k+1+k by omega]
    exact rewind (even_start (by omega) (by rw [next_sq];omega))

theorem one (hl : 7≤D) (h : D*D≤8*(B+1)+2*D) :
    OneReturn B (2*(B+1)+D) := by
  let a := D/2
  have hp : D=2*a ∨ D=2*a+1 := by unfold a;omega
  rcases hp with he|he
  · rw [he,double_sq] at h
    rw [he]
    exact equal (by omega) (by omega)
  · rw [he,plus_sq] at h
    rw [he,←Nat.add_assoc]
    exact mixed (by omega) (by omega)

theorem short (h : 4≤B) (ht : B≤15 ∨ B=17) :
    OneReturn B ((5*B+10)/2+2) := by
  let a := B/2
  have ha : 2≤a := by unfold a;omega
  have hg : (a+5)*(a+5)≤8*(B+1)+2*(a+5) := by
    rw [Nat.mul_add,Nat.add_mul,Nat.add_mul (a) (5),Nat.mul_comm a 5]
    by_cases he : B=17
    · have hk : a=8 := by unfold a;omega
      rw [hk];omega
    have hk : a≤7 := by unfold a;omega
    have hs := Nat.mul_le_mul_right (a-1) hk
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one] at hs
    have := Nat.mul_le_mul_left a (show 1≤a by omega)
    rw [Nat.mul_one] at this
    have : 2*a≤B := by unfold a;omega
    omega
  rw [show (5*B+10)/2+2=2*(B+1)+(a+5) by unfold a;omega]
  exact one (by omega) hg

#print axioms rewind
#print axioms one
#print axioms short
end LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin.Hook
