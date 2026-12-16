import QuietEdgeClip

/-!
# Two-sided bounds on the excess from just two boundary heights

Read the profile at n−m and n+m, with m the number of selected
sites. Each height determines quadratic lower and linear-in-time
upper bounds on the corresponding side's idle sum.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankEdge
open RankClip (profile past future)
open RankArea (cost)
open Tubes (area)
noncomputable section

def early (s : State) (n : Nat) (xs : List Point) := profile s n xs (n-xs.length)
def late (s : State) (n : Nat) (xs : List Point) := profile s n xs (n+xs.length)

variable {f : Nat → Nat} {a z w m d n : Nat} {upward : Bool} {s : State} {xs : List Point}

theorem upper (h : Ramp f upward a z) :
    let x := low upward (f a) (f z)
    let y := high upward (f a) (f z)
    area (idle f) a z≤y*((z-a)-(y-x)) := by
  dsimp only
  rw [←(holds h).2.2]
  have aux (i : Nat) (hi : a≤i) (hz : i<z) :
      idle f i≤high upward (f a) (f z)*pause f i :=
    Nat.mul_le_mul_right _ (bounds h hi (Nat.le_of_lt hz)).2
  suffices ∀ w, (∀ i, a≤i → i<z → idle f i≤w*pause f i) → area (idle f) a z≤w*area (pause f) a z
    from this _ aux
  clear h aux
  intro w aux
  induction z with
  | zero => simp [area]
  | succ z ih =>
    by_cases ha : a≤z
    · rw [last _ ha,last _ ha,Nat.mul_add]
      exact Nat.add_le_add (ih (fun i hi ht => aux i hi (by omega))) (aux _ ha (by omega))
    simp [area,show z+1-a=0 by omega]

theorem blend (hm : m≤d) (hw : w≤d-m) :
    w*(d-m-w)+m*w=w*(d-w) := by
  rw [Nat.mul_comm m w,←Nat.mul_add]
  congr 1
  omega

theorem early_account (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    let w := early s n xs
    let F := idle (profile s n xs)
    w*w≤area F 0 n ∧ area F 0 n≤w*(n-w) := by
  have hm := elapsed hd hb
  have ha := up hd hb (Nat.zero_le (n-xs.length)) (by omega)
  have hz := up hd hb (Nat.sub_le n xs.length) (Nat.le_refl _)
  have hw := holds ha
  have hx := holds hz
  have h₁ := upper ha
  have h₂ := upper hz
  have h₃ := toll hz
  simp only [low,high,ite_true,start_zero hd hb,peak hd hb,Nat.sub_zero,
    show n-(n-xs.length)=xs.length by omega] at hw hx h₁ h₂ h₃
  rw [show xs.length-(xs.length-profile s n xs (n-xs.length))=
    profile s n xs (n-xs.length) by omega] at h₂ h₃
  dsimp only [early]
  rw [Tubes.append _ (Nat.zero_le (n-xs.length)) (by omega)]
  exact ⟨by omega,Nat.le_trans (Nat.add_le_add h₁ h₂) (Nat.le_of_eq (blend hm (by omega)))⟩

theorem late_account (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    let w := late s n xs
    let F := idle (profile s n xs)
    w*w≤area F n (2*n+3) ∧ area F n (2*n+3)≤w*(n+3-w) := by
  have hm := elapsed hd hb
  have ha := down hd hb (Nat.le_refl _) (by omega : n≤n+xs.length)
  have hz := down hd hb (by omega : n≤n+xs.length) (by omega : n+xs.length≤2*n+3)
  have hw := holds ha
  have hx := holds hz
  have h₁ := upper ha
  have h₂ := upper hz
  have h₃ := toll ha
  have he := end_zero hd hb (Nat.le_refl _)
  simp only [low,high,Bool.false_eq_true,ite_false,he,peak hd hb,Nat.sub_zero,
    show n+xs.length-n=xs.length by omega,
    show 2*n+3-(n+xs.length)=n+3-xs.length by omega] at hw hx h₁ h₂ h₃
  rw [show xs.length-(xs.length-profile s n xs (n+xs.length))=
    profile s n xs (n+xs.length) by omega] at h₁ h₃
  dsimp only [late]
  rw [Tubes.append _ (by omega : n≤n+xs.length) (by omega),Nat.add_comm (area _ n (n+xs.length))]
  exact ⟨by omega,Nat.le_trans (Nat.add_le_add h₂ h₁)
    (Nat.le_of_eq (blend (by omega : xs.length≤n+3) (by omega)))⟩

end
end LangtonsAnt.BlackCountBound.Sluice.RankEdge
