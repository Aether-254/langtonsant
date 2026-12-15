import RibbonLens

/-!
# A fixed-phase sliding loss and its bounded difference equation

The window slides one tick at a time. Every comparison starts at
offset zero of the same template; the template does not keep a
global clock. A pair of binary inputs gives a difference sequence
shifted by one, taking values in {0,1,2}.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider

open Signal Spectrum Lens

def loss (f : Nat → Bool) (t : Nat) := Lens.cost (fun i => f (t+i)) 104 0

def atom (f : Nat → Bool) (t : Nat) : Nat := if f t then 1 else 0

def delta (f g : Nat → Bool) (t : Nat) := atom f t+1-atom g t

def Step (z : Nat → Nat) (t : Nat) :=
  z (t+104)+2*stencil z t=z t+2*stencil z (t+1)

def Same (f g : Nat → Bool) (m : Nat) := ∀ t<m, loss f t=loss g t

variable {f g : Nat → Bool} {t : Nat}

theorem atom_bound (f : Nat → Bool) (i : Nat) : atom f i≤1 := by
  unfold atom
  split <;> omega

theorem delta_eq (f g : Nat → Bool) (i : Nat) :
    delta f g i+atom g i=atom f i+1 :=
  Nat.sub_add_cancel (by have := atom_bound g i; omega)

theorem delta_bound (f g : Nat → Bool) (i : Nat) : delta f g i≤2 := by
  have := delta_eq f g i
  have := atom_bound f i
  omega

theorem delta_one : delta f g t=1 ↔ f t=g t := by
  unfold delta atom
  cases f t <;> cases g t <;> decide

theorem delta_stencil (f g : Nat → Bool) (t : Nat) :
    stencil (delta f g) t+stencil (atom g) t=stencil (atom f) t+4 := by
  have := delta_eq f g t
  have := delta_eq f g (t+14)
  have := delta_eq f g (t+47)
  have := delta_eq f g (t+57)
  unfold stencil
  omega

theorem loss_spec (f : Nat → Bool) (t : Nat) :
    loss f t+2*stencil (atom f) t=4+count f t 104 := by
  have he := population (fun i => f (t+i)) 104 (p:=0) (x:=0) (by decide)
  have hm : marks 0 104=4 := by have := whole (by decide : 104∣104) 0; omega
  have hc : count (fun i => f (t+i)) 0 104=count f t 104 := by simp [count]
  rw [hc,hm] at he
  simpa only [loss,stencil,atom,hist_short _ (Nat.le_refl 104) (by decide : 0<104),
    hist_short _ (Nat.le_refl 104) (by decide : 14<104),
    hist_short _ (Nat.le_refl 104) (by decide : 47<104),
    hist_short _ (Nat.le_refl 104) (by decide : 57<104),
    Nat.zero_add,Nat.add_zero,Nat.reduceLT, true_and] using he

theorem count_step (f : Nat → Bool) (t : Nat) :
    count f t 104+atom f (t+104)=atom f t+count f (t+1) 104 := by
  rw [atom,←count_succ,show 104+1=1+104 by decide,count_add]
  simp [atom,count_succ,count_zero]

theorem step (h : loss f t=loss g t) (h' : loss f (t+1)=loss g (t+1)) :
    Step (delta f g) t := by
  have := loss_spec f t
  have := loss_spec f (t+1)
  have := loss_spec g t
  have := loss_spec g (t+1)
  have := count_step f t
  have := count_step g t
  have := delta_eq f g t
  have := delta_eq f g (t+104)
  have := delta_stencil f g t
  have := delta_stencil f g (t+1)
  unfold Step
  omega

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.delta_eq
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.delta_bound
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.delta_one
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.delta_stencil
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.loss_spec
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.count_step
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.step
