import SignTraceContacts

/-!
# Eventual periods are invariant under finite changes of reference

The two reference colorings may be infinite; off the finite
list X they must agree up to a fixed global complement c.
All assertions here concern streams, not infinite Hamming totals.
-/

namespace LangtonsAnt.SignTrace

variable {R Q : Board} {X : List Point} {s : State} {T P : Nat} {c : Bool}

theorem exceptions (h : Apart R Q X c) (hs : Repeats (signal R s) T P) (hp : 0<P) :
    ∃ I : List Nat, I.length≤2*P*X.length ∧
      ∀ i, T≤i → i∉I → (signal R s i ^^ c)=signal Q s i := by
  obtain ⟨I,hl,he⟩ := contacts hs hp X
  exact ⟨I,hl,fun i hi hx => outside h (fun hp => hx ((he i).mpr ⟨hi,hp⟩))⟩

theorem transfer (h : Apart R Q X c) (hs : Repeats (signal R s) T P) (hp : 0<P) :
    ∃ U, T≤U ∧ (∀ i, U≤i → (signal R s i ^^ c)=signal Q s i) ∧
      Repeats (signal Q s) U P := by
  obtain ⟨U,hu,he⟩ := tail hs hp X
  refine ⟨U,hu,fun i hi => outside h (he _ hi),?_⟩
  intro i hi
  rw [←outside h (he (i+P) (by omega)),←outside h (he i hi),hs _ (by omega)]

theorem consequent (h : Apart R Q X c) (hs : Eventual (signal R s) P) :
    Eventual (signal Q s) P := by
  by_cases hp : 0<P
  · obtain ⟨T,hT⟩ := hs
    obtain ⟨U,_,_,hu⟩ := transfer h hT hp
    exact ⟨U,hu⟩
  rw [show P=0 by omega]
  exact ⟨0,fun _ _ => rfl⟩

theorem same_period (h : Apart R Q X c) :
    Eventual (signal R s) P ↔ Eventual (signal Q s) P :=
  ⟨consequent h,consequent (reverse h)⟩

theorem to_reads (h : Apart R plain X c) :
    Eventual (signal R s) P ↔ Eventual (readColor s) P := by
  rw [←reads]
  exact same_period h

theorem finite (h : FiniteSupport R) :
    Eventual (signal R s) P ↔ Eventual (readColor s) P := by
  obtain ⟨X,hx⟩ := h
  apply to_reads (X:=X) (c:=false)
  intro p hp
  cases he : R p
  · rfl
  exact (hp (hx _ he)).elim

theorem least (h : Apart R Q X c) :
    (0<P ∧ Eventual (signal R s) P ∧
        ∀ q, 0<q → Eventual (signal R s) q → P≤q) ↔
      (0<P ∧ Eventual (signal Q s) P ∧
        ∀ q, 0<q → Eventual (signal Q s) q → P≤q) := by
  simp only [same_period h]

end LangtonsAnt.SignTrace
