import SignTraceTransfer
import CanonicalClock

/-!
# Least positive periods of finitely related streams

A nonzero period valid from one start pulls back every eventual
period to that start. Consequently equality of the two eventual
period sets transfers a full primitive clock, but not its onset.
-/

namespace LangtonsAnt.SignTrace.Onset

abbrev Stream := Nat → Bool

structure Primitive (f : Stream) (a p : Nat) : Prop where
  pos : 0<p
  law : ∀ T P, Repeats f T P ↔ P=0 ∨ a≤T ∧ p∣P

variable {f g : Stream} {a b p T P : Nat} {s : State} {v : Point} {R : Board}

theorem pull (h : Repeats f a p) (hp : 0<p) (he : Eventual f P) : Repeats f a P := by
  obtain ⟨b,hb⟩ := he
  intro i hi
  have := Nat.le_mul_of_pos_right b hp
  have hh := hb (i+b*p) (by omega)
  rw [show i+b*p+P=i+P+b*p by omega,multiples h (by omega : a≤i+P),multiples h hi] at hh
  exact hh

theorem base (h : Primitive f a p) : Repeats f a p :=
  (h.law a p).mpr (Or.inr ⟨Nat.le_refl _,Nat.dvd_refl _⟩)

theorem least (h : Primitive f a p) (he : Repeats f T P) (hp : 0<P) :
    a≤T ∧ p∣P :=
  ((h.law T P).mp he).resolve_left (by omega)

theorem unique (h : Primitive f a p) (g : Primitive f b P) : a=b ∧ p=P := by
  have hl := least h (base g) g.pos
  have hr := least g (base h) h.pos
  exact ⟨Nat.le_antisymm hl.1 hr.1,Nat.dvd_antisymm hl.2 hr.2⟩

theorem change (h : Primitive f a p) (he : ∀ P, Eventual f P ↔ Eventual g P) :
    ∃ b, Primitive g b p := by
  have hgp := (he p).mp ⟨a,base h⟩
  obtain ⟨b,hb,hb'⟩ := exists_first_nat (fun b => Repeats g b p) hgp
  refine ⟨b,h.pos,?_⟩
  intro T P
  constructor
  · intro ht
    by_cases hp : P=0
    · exact Or.inl hp
    have hp' : 0<P := by omega
    obtain ⟨U,hu⟩ := (he P).mpr ⟨T,ht⟩
    exact Or.inr ⟨Nat.le_of_not_lt (fun hlt => hb' T hlt (pull ht hp' hgp)),
      (least h hu hp').2⟩
  rintro (rfl|⟨ht,k,rfl⟩)
  · exact fun _ _ => rfl
  intro i hi
  rw [Nat.mul_comm]
  exact multiples hb (by omega) k

theorem physical (h : Oblique.Clock.Fundamental s a p v) :
    Primitive (readColor s) a p :=
  ⟨h.pos,fun _ _ => h.read_iff⟩

theorem observed (h : Oblique.Clock.Fundamental s a p v) (hf : FiniteSupport R) :
    ∃ b, Primitive (signal R s) b p :=
  change (physical h) (fun _ => (SignTrace.finite hf).symm)

end LangtonsAnt.SignTrace.Onset
