import RippleStairs
import RippleCapacity

/-!
# Exact stopping time on the planted periodic signal

At budget m = 18 + 22k + j, 0≤j<22, the first possible uniform
certification on this one signal occurs at observation
89 + 104k + offset(j). Before that, an opposite-key impostor is
possible. The rival need not itself be periodic.
-/
namespace LangtonsAnt.Ripple.Garden
open Hunt (deadline)

def width (m : Nat) := 86+offset ((m-18)%22)+104*((m-18)/22)
def delay (m : Nat) := width m+3

variable {m j k N : Nat}

theorem delay_formula (h : j<22) (k : Nat) :
    delay (18+j+22*k)=89+offset j+104*k := by
  simp only [delay,width]
  rw [show (18+j+22*k-18)%22=j by omega,show (18+j+22*k-18)/22=k by omega]
  omega

theorem crossing (h : 18≤m) : other (width m)=m ∧ other (width m+1)=m+1 := by
  have hh := ticks (Nat.mod_lt (m-18) (by decide : 0<22)) ((m-18)/22)
  have he : 18+(m-18)%22+22*((m-18)/22)=m := by omega
  rw [he] at hh
  exact hh

theorem fit (h : 15≤m) : Light planted m := by
  obtain ⟨L,hl,hL⟩ := planted_light
  exact ⟨L,Nat.le_trans hl h,hL⟩

theorem copy (h : 18≤m) :
    ∃ b : State, Light b m ∧ key b= !(key planted) ∧
      Same (signal b) (signal planted) (width m+2) := by
  apply (minimal (x:=signal planted) (k:= !key planted) (n:=width m) (m:=m)).mpr
  rw [check_uniform]
  exact ⟨valid_signal planted _,Nat.le_of_eq (crossing h).1⟩

theorem prior_ambiguity (h : 18≤m) (hn : N<delay m) :
    ∃ b : State, Light b m ∧ Same (signal b) (signal planted) N ∧ key b≠key planted := by
  obtain ⟨b,hb,hk,he⟩ := copy h
  unfold delay at hn
  exact ⟨b,hb,he.limit (by omega),by rw [hk];simp⟩

theorem on_signal (h : 18≤m) (N : Nat) :
    identify (sample (signal planted) N) m=some (key planted) ↔ delay m≤N := by
  have hs := fit (m:=m) (by omega)
  rw [identify_sample,optimal hs]
  constructor
  · intro hp
    apply Nat.le_of_not_lt
    intro hl
    obtain ⟨b,hb,he,hk⟩ := prior_ambiguity h hl
    exact hk (hp b hb he)
  · intro hn
    have ht := (exact_stop hs (width m+1)).mpr
      (by change m<other (width m+1);rw [(crossing h).2];omega)
    intro b hb he
    exact (optimal hs _).mp ht b hb (he.limit (by unfold delay at hn;omega))

theorem lower_deadline (h : 18≤m) : delay m≤deadline m :=
  (on_signal h _).mp ((Hunt.exact_length m _).mpr (Nat.le_refl _) planted (fit (by omega)))

theorem repeated (k : Nat) : delay (18+22*k)=89+104*k :=
  delay_formula (j:=0) (by decide) k

theorem delay_bounds (h : 18≤m) : 52*m≤11*delay m+315 ∧ 11*delay m≤52*m+43 := by
  obtain ⟨_,_,_,hl,hh⟩ := of_decide_eq_true
    (List.all_eq_true.mp stairs _ (List.mem_range.mpr (Nat.mod_lt (m-18) (by decide : 0<22))))
  unfold delay width
  omega

end LangtonsAnt.Ripple.Garden
