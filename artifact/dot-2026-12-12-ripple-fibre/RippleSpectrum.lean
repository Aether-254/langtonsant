import RippleInverse

/-!
# Primitive first-visit and inverse-budget clocks

An eventual growth law counts distinct queries, not records on the
edge of a bounding box. A period for the first-visit bit is equivalent
to a growth law at some integral rate. Two rates must agree.
-/
namespace LangtonsAnt.Ripple.Fibre

def Beat (a : State) (P : Nat) :=
  ∃ T, ∀ n, T≤n → (Fresh a (n+P) ↔ Fresh a n)

variable {a b : State} {f : Nat → Nat} {U V P Q K L : Nat}

theorem Grows.every (h : Grows f P K) :
    ∃ T, ∀ n, T≤n → ∀ j, f (n+P*j)=f n+K*j := by
  obtain ⟨T,hT⟩ := h
  refine ⟨T,?_⟩
  intro n hn j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ P,←Nat.add_assoc n,hT _ (by omega),ih,Nat.mul_succ K,Nat.add_assoc]

theorem Grows.multiply (h : Grows f P K) (j : Nat) : Grows f (P*j) (K*j) := by
  obtain ⟨T,hT⟩ := h.every
  exact ⟨T,fun n hn => hT n hn j⟩

theorem Grows.rate (h : Grows f P K) (g : Grows f Q L) : K*Q=L*P := by
  obtain ⟨T,hT⟩ := h.every
  obtain ⟨S,hS⟩ := g.every
  have h₁ := hT (S+T) (by omega) Q
  have h₂ := hS (S+T) (by omega) P
  rw [Nat.mul_comm P Q] at h₁
  exact Nat.add_left_cancel (h₁.symm.trans h₂)

theorem Grows.beat (h : Grows (volume a) P K) : Beat a P := by
  obtain ⟨T,hT⟩ := h
  refine ⟨T,?_⟩
  intro n hn
  rw [←counted,←counted,show n+P+1=n+1+P by omega,hT _ (by omega),hT _ hn]
  omega

theorem Beat.growth (h : Beat a P) : ∃ K, Grows (volume a) P K := by
  obtain ⟨T,hT⟩ := h
  have hm : volume a T≤volume a (T+P) :=
    (roll_clean _ _).length_le_of_subset (roll_mono _ (by omega))
  refine ⟨volume a (T+P)-volume a T,T,?_⟩
  intro n hn
  induction hn with
  | refl => omega
  | @step n hn ih =>
    have hh := matched (hT n hn)
    rw [show n.succ+P=n+P+1 by omega,show n.succ=n+1 from rfl]
    omega

theorem beat_iff : Beat a P ↔ ∃ K, Grows (volume a) P K :=
  ⟨Beat.growth,by rintro ⟨_,h⟩;exact h.beat⟩

theorem tail_invariant (h : readColor (run a U)=readColor (run b V)) :
    Grows (volume a) P K ↔ Grows (volume b) P K :=
  ⟨transport h.symm,transport h⟩

theorem observed (hf : FiniteSupport a.board) :
    Clock a P K ↔ Grows (volume a) P K := by
  rw [clock_iff hf]
  exact tail_invariant (a:=step a) (b:=a) (U:=0) (V:=1) rfl

theorem beat_observed (hf : FiniteSupport a.board) :
    Beat a P ↔ ∃ K, Clock a P K := by
  rw [beat_iff]
  exact exists_congr (fun _ => (observed hf).symm)

end LangtonsAnt.Ripple.Fibre
