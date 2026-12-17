import SnowTillerOpen

/-!
# Sharp charged half-rate windows

The board may have arbitrary support. Both the volume gain
and the mark charge use first-ever visits in [T,T+n).
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Wake.Tiller
open Ink Survey Shoal Rail Ratchet

variable {s : State} {n T C M : Nat}

theorem positive (ht : 0<T) (s : State) (n : Nat) :
    2*gain s T n≤n+4*marks s T n+6 := by
  rcases (show T=1 ∨ T=2 ∨ 3≤T by omega) with rfl|rfl|h
  · exact one s n
  · exact two s n
  exact window h s n

theorem all (s : State) (T n : Nat) :
    2*gain s T n≤n+4*marks s T n+7 := by
  by_cases ht : 0<T
  · have := positive ht s n
    omega
  rw [show T=0 by omega]
  by_cases hn : 1≤n
  · have := positive (by omega : 0<0+1) s (n-1)
    have := Survey.price s 0 1
    rw [split_gain s 0 hn,split_marks s 0 hn]
    omega
  have := Survey.price s 0 n
  omega

theorem initial (s : State) (n : Nat) : 2*reach s n≤n+4*marks s 0 n+7 := by
  have h := all s 0 n
  unfold gain at h
  rwa [Nat.zero_add,show reach s 0=0 by rfl,Nat.sub_zero] at h

theorem cover {ps : List Point} (hc : ∀ p, s.board p=true → p∈ps) (n : Nat) :
    2*reach s n≤n+4*ps.length+7 := by
  have := initial s n
  have := mark_bound hc 0 n
  omega

theorem from_zero (s : State) (n : Nat) : gain s 0 n=reach s n := by
  unfold gain
  rw [Nat.zero_add,show reach s 0=0 by rfl,Nat.sub_zero]

theorem from_one (s : State) (n : Nat) : gain s 1 n=reach s (n+1)-1 := by
  unfold gain
  rw [Nat.add_comm 1 n,show reach s 1=1 by rfl]

theorem contacts (B : Nat) :
    (evenLine B).black.Nodup ∧ (evenLine B).black.length=B ∧
    gain (evenLine B).toState 0 (8*B+13)=6*B+10 ∧
    marks (evenLine B).toState 0 (8*B+13)=B ∧
    gain (evenLine B).toState 1 (8*B+12)=6*B+9 ∧
    marks (evenLine B).toState 1 (8*B+12)=B := by
  obtain ⟨hd,hb,hv,_⟩ := Cape.contact B
  have hc : ∀ p, (evenLine B).toState.board p=true → p∈(evenLine B).black :=
    fun _ h => of_decide_eq_true h
  have h₀ : gain (evenLine B).toState 0 (8*B+13)=6*B+10 := by
    exact (from_zero _ _).trans hv
  have h₁ : gain (evenLine B).toState 1 (8*B+12)=6*B+9 := by
    exact (from_one _ _).trans (congrArg (fun t => t-1) hv)
  refine ⟨hd,hb,h₀,?_,h₁,?_⟩
  · have := all (evenLine B).toState 0 (8*B+13)
    have := mark_bound hc 0 (8*B+13)
    omega
  have := one (evenLine B).toState (8*B+12)
  have := mark_bound hc 1 (8*B+12)
  omega

theorem late_contact (M : Nat) :
    ∃ (f : FiniteState) (T : Nat), M≤T ∧ 3≤T ∧ Regular f.toState T 8 ∧
      gain f.toState T 8=6 ∧ marks f.toState T 8=0 := by
  obtain ⟨f,T,_,_,ht,hc,hv⟩ := Shoal.cofinal (max M 3)
  refine ⟨f,T,by omega,by omega,fun i hi _ => hc.prior i hi,hv,mark_free ?_⟩
  intro i hi _ hr
  exact hc.prior i hi (fun hf => Bool.false_ne_true ((hc.light i hi hf).symm.trans hr))

theorem sharp :
    (∀ (s : State) T n, FiniteSupport s.board →
      2*gain s T n≤n+4*marks s T n+C) ↔ 7≤C := by
  constructor
  · intro h
    obtain ⟨_,_,hv,hm,_⟩ := contacts 0
    have := h _ 0 (8*0+13) (evenLine 0).finiteSupport
    omega
  intro h s T n _
  have := all s T n
  omega

theorem sharp_positive :
    (∀ (s : State) T n, FiniteSupport s.board → 0<T →
      2*gain s T n≤n+4*marks s T n+C) ↔ 6≤C := by
  constructor
  · intro h
    obtain ⟨_,_,_,_,hv,hm⟩ := contacts 0
    have := h _ 1 (8*0+12) (evenLine 0).finiteSupport (by omega)
    omega
  intro h s T n _ ht
  have := positive ht s n
  omega

theorem sharp_regular :
    (∀ (s : State) T n, FiniteSupport s.board → M≤T → 3≤T → Regular s T n →
      2*gain s T n≤n+4*marks s T n+C) ↔ 4≤C := by
  constructor
  · intro h
    obtain ⟨f,T,ht,hs,hr,hv,hm⟩ := late_contact M
    have := h _ _ _ f.finiteSupport ht hs hr
    omega
  intro h s T n _ _ ht hr
  have := regular ht hr
  omega

#print axioms positive
#print axioms all
#print axioms initial
#print axioms cover
#print axioms contacts
#print axioms late_contact
#print axioms sharp
#print axioms sharp_positive
#print axioms sharp_regular
end LangtonsAnt.Oblique.Clock.Snow.Wake.Tiller
