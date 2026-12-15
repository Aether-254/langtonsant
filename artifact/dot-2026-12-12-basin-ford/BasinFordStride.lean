import BasinFordForward

/-!
# Propagating two-step advance back to the exact onset

On an exact translating suffix, an asymptotic stride identity is
valid all the way back to time zero of that suffix. It makes the
head trajectory injective, not just asymptotically injective.
-/
namespace LangtonsAnt.Basin.Ford
open Ripple.Fibre

def Stride (s : State) (i : Nat) := (run s (i+2)).pos.1=(run s i).pos.1+1

def Straight (s : State) := ∀ i, Stride s i

variable {s : State} {P t i j : Nat} {v : Point}

theorem Forward.odd (hf : Forward s t) (k : Nat) :
    (run s (t+2*k+1)).pos.1=(run s t).pos.1+k := by
  obtain ⟨hd,hx⟩ := hf k
  rw [run_succ,(vertical _ (by rw [hd];rfl)).1,hx]

theorem Forward.stride (hf : Forward s t) (hi : t≤i) : Stride s i := by
  let k := (i-t)/2
  have h : i=t+2*k ∨ i=t+2*k+1 := by unfold k;omega
  unfold Stride
  rcases h with ha|ha <;> rw [ha]
  · rw [show t+2*k+2=t+2*(k+1) by omega,(hf _).2,(hf _).2]
    omega
  · rw [show t+2*k+1+2=t+2*(k+1)+1 by omega,hf.odd,hf.odd]
    omega

theorem back (h : HighwayFrom s 0 P v) (hh : Stride s (i+P)) : Stride s i := by
  unfold Stride at *
  rw [show i+P+2=i+2+P by omega,(h _ (Nat.zero_le _)).1,
    (h _ (Nat.zero_le _)).1] at hh
  dsimp only at hh
  omega

theorem Forward.straight (hf : Forward s t) (h : HighwayFrom s 0 P v) (hp : 0<P) :
    Straight s := by
  intro i
  have hh (a b : Nat) : t≤a+P*b → Stride s a := by
    induction b generalizing a with
    | zero => intro ha;exact hf.stride (by omega)
    | succ b hb =>
      intro ha
      rw [Nat.mul_succ] at ha
      exact back h (hb (a+P) (by omega))
  exact hh i t (by have := Nat.le_mul_of_pos_left t hp;omega)

theorem Straight.mono (h : Straight s) (hi : i≤j) : (run s i).pos.1≤(run s j).pos.1 := by
  obtain ⟨k,rfl⟩ : ∃ k, j=i+k := ⟨j-i,by omega⟩
  induction k with
  | zero => exact Int.le_refl _
  | succ k ih =>
    have hh := h (i+k)
    unfold Stride at hh
    have hu := prefix_bound (run s (i+k+1)) 1
    rw [←run_add,show i+k+1+1=i+k+2 by omega] at hu
    rw [show i+k.succ=i+k+1 by omega]
    omega

theorem Straight.fresh (h : Straight s) (i : Nat) : Fresh s i := by
  intro j hj he
  by_cases hm : i=j+1
  · rw [hm,run_succ,step] at he
    cases hd : turn ((run s j).board (run s j).pos) (run s j).dir <;>
      simp only [hd,move,Prod.ext_iff] at he <;> omega
  have hx := h.mono (show j+2≤i by omega)
  have hy := h j
  unfold Stride at hy
  rw [he] at hy
  omega

end LangtonsAnt.Basin.Ford
