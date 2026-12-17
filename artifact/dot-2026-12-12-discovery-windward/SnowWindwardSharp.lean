import SnowWindward
import SnowGale

/-!
# Equality arbitrarily late as the finite seed varies

The witnesses use the unmarked five-query ending of Cape,
with the first two old hits omitted. Every black read from
this start onward has a positive-time predecessor.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Wake.Windward
open Survey Rail Hail Late Ratchet

variable {M C : Nat}

theorem contact (B : Nat) :
    let s := (evenLine B).toState
    let T := 8*B+10
    gain s T 3=3 ∧ marks s T 3=0 ∧ (∀ i, T≤i → Safe s i) := by
  have hs : ∀ i, 8*B+10≤i → Safe (evenLine B).toState i :=
    fun _ hi => Gale.safe (by omega)
  obtain ⟨h₀,h₃,_⟩ := Cape.block (Nat.le_refl B)
  refine ⟨?_,mark_free (fun i hi _ => hs i hi),hs⟩
  change reach (evenLine B).toState (8*B+13)-reach (evenLine B).toState (8*B+10)=3
  omega

theorem cofinal (M : Nat) :
    ∃ (f : FiniteState) (T : Nat), f.black.Nodup ∧ f.black.length=M ∧
      M≤T ∧ 3≤T ∧ gain f.toState T 3=3 ∧ marks f.toState T 3=0 ∧
      ∀ i, T≤i → Safe f.toState i := by
  obtain ⟨hd,hb,_⟩ := even M
  exact ⟨evenLine M,8*M+10,hd,hb,by omega,by omega,contact M⟩

theorem finite_sharp :
    (∀ (s : State) T n, FiniteSupport s.board → M≤T → 3≤T →
      (∀ i, T≤i → Safe s i) → 5*gain s T n≤3*n+C) ↔ 6≤C := by
  constructor
  · intro h
    obtain ⟨f,T,_,_,hm,ht,hv,_,hs⟩ := cofinal M
    have hf : FiniteSupport f.toState.board := ⟨f.black,fun _ he => of_decide_eq_true he⟩
    have := h _ T 3 hf hm ht hs
    omega
  intro h s T n _ _ ht hs
  have := settled (s:=s) (n:=n) ht (fun i hi _ => hs i hi)
  omega

theorem quiet_sharp :
    (∀ (s : State) T n, M≤T → 3≤T →
      (∀ i, T≤i → i<T+n → ¬ExceptionAt s i) →
      5*gain s T n≤3*n+6*marks s T n+C) ↔ 6≤C := by
  constructor
  · intro h
    obtain ⟨f,T,_,_,hm,ht,hv,hb,hs⟩ := cofinal M
    have := h f.toState T 3 hm ht (fun i hi _ e => e.2.2 (hs i hi e.1))
    omega
  intro h s T n _ ht hs
  have := quiet ht hs
  omega

#print axioms contact
#print axioms cofinal
#print axioms finite_sharp
#print axioms quiet_sharp
end LangtonsAnt.Oblique.Clock.Snow.Wake.Windward
