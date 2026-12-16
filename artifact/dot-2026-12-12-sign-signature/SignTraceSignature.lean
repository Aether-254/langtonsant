import SignSignatureExtract

/-!
# Constant-state arithmetic queries for a checked profile

No contact search, trajectory evaluation or period simulation
is needed to evaluate more proposed starts and lags.
-/

namespace LangtonsAnt.SignTrace.Signature

def request (start p T Q : Nat) : Option Nat :=
  if Q=0 then some 0 else if start≤T ∧ p∣Q then some (Q/p) else none

def shiftAt (r : Profile) (T Q : Nat) : Option Point :=
  (request r.u r.p T Q).map (Oblique.Clock.times r.v)

def stepAt (r : Profile) (T Q : Nat) : Option Int :=
  (request r.a r.p T Q).map fun k : Nat => (k:Int)*r.d

variable {f : FiniteState} {u p T Q : Nat} {v : Point} {r : Profile} {d : Int}

theorem mapped {α : Type} (g : Nat → α) (y : α) (hp : 0<p) :
    (request u p T Q).map g=some y ↔ (Q=0 ∧ y=g 0) ∨
      u≤T ∧ ∃ k : Nat, 0<k ∧ Q=p*k ∧ y=g k := by
  by_cases he : Q=0
  · subst Q
    rw [request,ite_eq_left rfl,Option.map_some,Option.some.injEq]
    constructor
    · exact fun hh => Or.inl ⟨rfl,hh.symm⟩
    rintro (⟨_,h⟩|⟨_,k,hk,hq,_⟩)
    · exact h.symm
    have := Nat.mul_pos hp hk
    omega
  rw [request,ite_eq_right he]
  split
  · rename_i hh
    obtain ⟨hu,hd⟩ := hh
    rw [Option.map_some,Option.some.injEq]
    constructor
    · intro hy
      have hm := Nat.mul_div_cancel' hd
      have hpos : 0<Q/p := by
        apply Nat.pos_of_ne_zero
        intro hz
        rw [hz,Nat.mul_zero] at hm
        exact he hm.symm
      exact Or.inr ⟨hu,Q/p,hpos,hm.symm,hy.symm⟩
    rintro (⟨h,_⟩|⟨_,k,_,rfl,hy⟩)
    · contradiction
    rw [Nat.mul_div_cancel_left _ hp,hy]
  rename_i hn
  constructor
  · intro hh
    contradiction
  rintro (⟨h,_⟩|⟨hu,k,_,hq,_⟩)
  · contradiction
  exact (hn ⟨hu,k,hq⟩).elim

theorem shiftAt_iff (hr : Certified f r) :
    shiftAt r T Q=some v ↔ HighwayFrom f.toState T Q v := by
  rw [shiftAt,mapped _ _ hr.clock.motion.pos,translation hr]
  simp [Oblique.Clock.times]

theorem stepAt_iff (hr : Certified f r) :
    stepAt r T Q=some d ↔ Affine f.toState T Q d := by
  rw [stepAt,mapped _ _ hr.clock.motion.pos,affine hr]
  simp

theorem answers {U P : Nat} {w : Point} (he : extract f U P w=some r) (T Q : Nat) :
    (∀ v, shiftAt r T Q=some v ↔ HighwayFrom f.toState T Q v) ∧
    (∀ d, stepAt r T Q=some d ↔ Affine f.toState T Q d) := by
  have hr := (extract_iff.mp he).2.2
  exact ⟨fun _ => shiftAt_iff hr,fun _ => stepAt_iff hr⟩

end LangtonsAnt.SignTrace.Signature
