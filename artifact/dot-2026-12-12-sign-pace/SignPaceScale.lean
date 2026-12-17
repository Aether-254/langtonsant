import SignPaceLocal

/-!
# Local versus global scale under a stable period

One W works for all actual read limits and all fixed source horizons.
The late source cutoff may depend on the horizon. In the slow case
no cutoff works for all horizons together.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Pace

open Bilateral Bilateral.Active Price

variable {s z : State} {P T U W A R a b i j m n t K : Nat} {xs : List Nat}

def Firm (s : State) (W : Nat) :=
  ∀ n, ∃ R, ∀ a b t, R≤a → a≤b → b≤t → t≤a+n →
    t-b≤(W+1)*bill s a b t+W

def Cheap (s : State) (W a b t : Nat) :=
  a≤b ∧ b≤t ∧ (W+1)*bill s a b t+W<t-b

theorem firm (h : Stable s P) (hp : 0<P) (hc : Core s P U W) : Firm s W := by
  intro n
  obtain ⟨R,_,hr⟩ := band h hp hc n
  exact ⟨R,fun a b t ha hb ht hn => hr.bill ha hb ht (by omega)⟩

theorem Ceiling.burst (h : Ceiling z W) : Burst z := by
  apply burst_price.mpr
  refine ⟨0,2*(W+1),by omega,?_⟩
  intro L
  let t := L+2*W+1
  have ht : 2*W<t := by unfold t;omega
  have hh := h.bill (a:=0) (b:=0) (Nat.le_refl _) (Nat.zero_le t)
  refine ⟨0,t,Nat.le_refl _,by unfold t;omega,?_⟩
  rw [Nat.mul_assoc]
  omega

theorem dichotomy (h : Stable s P) (hp : 0<P) :
    ∃ W, Firm s W ∧ ∀ z, Cluster s z → Ceiling z W ∧ Burst z := by
  obtain ⟨U,W,hc⟩ := core h hp
  refine ⟨W,firm h hp hc,?_⟩
  intro z hz
  have he := ceiling h hp hc hz
  exact ⟨he,he.burst⟩

theorem costly (h : Firm s W) (n : Nat) :
    ∃ R, ∀ a b t, R≤a → Cheap s W a b t → a+n<t := by
  obtain ⟨R,hr⟩ := h n
  refine ⟨R,?_⟩
  rintro a b t ha ⟨hb,ht,he⟩
  exact Nat.lt_of_not_ge (fun hn => (Nat.not_le_of_lt he) (hr a b t ha hb ht hn))

theorem cheap (h : Slow s) (W a : Nat) :
    ∃ L, ∀ b t, a≤b → b+L≤t → Cheap s W a b t := by
  obtain ⟨N,hn⟩ := slow_iff.mp h a (2*(W+1))
  refine ⟨N+2*W+1,?_⟩
  intro b t hb ht
  have hh := hn b t hb (by omega)
  rw [Nat.mul_assoc] at hh
  exact ⟨hb,by omega,by omega⟩

theorem escape (hs : Supply s) (h : Stable s P) (hp : 0<P) (hu : Age.Unlimited s) :
    ∃ W, (∀ z, Cluster s z → Ceiling z W ∧ Burst z) ∧
      (∀ n, ∃ R, ∀ a b t, R≤a → Cheap s W a b t → a+n<t) ∧
      (∀ a, ∃ L, ∀ b t, a≤b → b+L≤t → Cheap s W a b t) := by
  obtain ⟨W,hh,he⟩ := dichotomy h hp
  exact ⟨W,he,costly hh,cheap (free hs h hp hu) W⟩

end LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Pace
