import BasinSpliceFamily
import RippleComplement

/-!
# Reflected complements exchange black and white discoveries

The reflected carrier is x ↦ −1−x. Its displacement is reflected
linearly, x ↦ −x. The two starts need not have finite support.
-/
namespace LangtonsAnt.Basin.Splice
open Ripple Ripple.Fibre Spray

variable {a : State} {v : Point} {m P K C T : Nat}

theorem reflected (h : HighwayFrom a T P v) : HighwayFrom (negative a) T P (mirror v) := by
  intro n hn
  rw [negative_run,negative_run]
  obtain ⟨hp,hd⟩ := h n hn
  simp only [negative,hp,hd,reflect,mirror,Prod.mk.injEq]
  exact ⟨⟨by omega,trivial⟩,trivial⟩

theorem reflected_fresh (a : State) (n : Nat) : Fresh (negative a) n ↔ Fresh a n := by
  have hi (p q : Point) : reflect p=reflect q ↔ p=q := by
    constructor
    · intro h;simpa only [invol] using congrArg reflect h
    · exact congrArg _
  simp only [Fresh,negative_run]
  simp only [negative,ne_eq,hi]

theorem reflected_volume (a : State) (n : Nat) : volume (negative a) n=volume a n := by
  induction n with
  | zero => rfl
  | succ n ih => have := matched (reflected_fresh a n);omega

theorem exchange (a : State) (n : Nat) :
    initiallyBlack (negative a) n+initiallyBlack a n=volume a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count_step,count_step]
    have h₁ := Spray.test a n
    have h₂ := Spray.test (negative a) n
    rw [negative_read,reflected_fresh] at h₂
    by_cases h : Fresh a n
    · rw [(counted _ _).mpr h]
      cases hc : readColor a n <;> simp [h,hc] at h₁ h₂ <;> simp [h₁,h₂] <;> omega
    · rw [(retained _ _).mpr h]
      simp [h] at h₁ h₂
      simp [h₁,h₂,ih]

theorem exchange_gain (hk : Grows (volume a) P K) (hc : Grows (initiallyBlack a) P C) :
    C≤K ∧ Grows (initiallyBlack (negative a)) P (K-C) := by
  obtain ⟨N,hN⟩ := hk
  obtain ⟨M,hM⟩ := hc
  have hi (i : Nat) : initiallyBlack (negative a) (N+M)≤initiallyBlack (negative a) (N+M+i) := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih => rw [←Nat.add_assoc,count_step];omega
  have recalc (n : Nat) (hn : N+M≤n) :
      initiallyBlack (negative a) (n+P)+C=initiallyBlack (negative a) n+K := by
    have ht := exchange a (n+P)
    rw [hN _ (by omega),hM _ (by omega),←exchange] at ht
    omega
  have hl : C≤K := by have := hi P;have := recalc (N+M) (by omega);omega
  exact ⟨hl,N+M,fun n hn => by have := recalc n hn;omega⟩

theorem Attains.reflect (h : Attains a m P C v) :
    Attains (negative a) m P (2*m+2-C) (mirror v) := by
  have hs : peak (mirror v)=m := by simpa [peak,mirror] using h.size
  have hp := h.late
  have hv : 0<m := by
    rw [← h.size]
    exact Ford.Weave.positive_peak (h.motion.drift_ne_zero (by omega))
  have hm := reflected h.motion
  have hg : Grows (volume (negative a)) P (2*m+2) := by
    simpa only [Grows,reflected_volume] using h.discovery
  have ht (Q : Nat) : Beat (negative a) Q ↔ P∣Q := by
    simp only [←h.primitive,Beat,reflected_fresh]
  refine ⟨hs,hp,hm,?_,hg,(exchange_gain h.discovery h.pigment).2,ht _,?_,?_⟩
  · intro hf
    have hh := Basin.discovery hf hm (by omega) hg
    rw [hs] at hh;omega
  · intro T Q w hq hh
    exact Nat.le_of_dvd hq ((ht Q).mp ((occupied hh hq).mpr rfl).beat)
  · intro T
    have hx : HighwayFrom (negative a) T P (mirror v) := fun n _ => hm n (Nat.zero_le _)
    have hh := Gap.saturated hx (by omega) hg (by rw [hs])
    rwa [hs] at hh

end LangtonsAnt.Basin.Splice
