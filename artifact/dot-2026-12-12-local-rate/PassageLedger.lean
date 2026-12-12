import PassageRate
import PassageSlabs

/-!
# A finite local toll

A slab between A and B is initially fresh strictly east of A. Work performed
before reaching A, west of A, or after attaining B is irrelevant to the bound.
All charges below are local, and a failure gives a translating witness by the
observed horizon, not just qualitative eventual translation.
-/
namespace LangtonsAnt.FinitePassage
open EastExcursionReplay

theorem Witnessed.unshift {s : State} {T n : Nat} (h : Witnessed (run s T) n) :
    Witnessed s (T+n) := by
  obtain ⟨u,P,v,hp,ht,hv,hh,hr⟩ := h
  refine ⟨T+u,P,v,hp,by omega,hv,?_,?_⟩
  · intro j hj
    have h' := hh (j-T) (by omega)
    rw [← run_add, ← run_add, show T+(j-T+P)=j+P by omega,show T+(j-T)=j by omega] at h'
    exact h'
  · intro j
    have h' := hr j
    unfold readColor at h' ⊢
    simp only [← run_add, Nat.add_assoc] at h' ⊢
    exact h'

theorem fresh_record_charge {s : State} {T n : Nat} {X : Int} (k : Nat)
    (ht : (run s T).pos.1 < X) (hw : ∀ p : Point, X ≤ p.1 → (run s T).board p = false)
    (h : ¬ Witnessed s (T+n)) :
    k * ((run s (T+n)).pos.1 + 1 - X).toNat ≤ 2*n + slack k := by
  rw [run_add]
  apply Nat.le_of_not_lt
  intro hfast
  obtain ⟨u,P,v,hp,ht',_,hh,hr⟩ := catalogue_trigger (k := k) (N := n) ht hw hfast
  exact h (Witnessed.unshift (T := T) ⟨u,P,v,hp,ht',hh.drift_ne_zero hp,hh,hr⟩)

theorem directional_record (s : State) (T : Nat) :
    ∃ i ≤ T, ∀ j ≤ T, (run s j).pos.1 ≤ (run s i).pos.1 := by
  induction T with
  | zero =>
    refine ⟨0,by omega,fun j hj => ?_⟩
    rw [show j = 0 by omega]
    exact Int.le_refl _
  | succ T ih =>
    obtain ⟨i,hi,hm⟩ := ih
    by_cases he : (run s (T+1)).pos.1 ≤ (run s i).pos.1
    · refine ⟨i,by omega,fun j hj => ?_⟩
      by_cases h : j = T+1
      · rwa [h]
      · exact hm j (by omega)
    · refine ⟨T+1,by omega,fun j hj => ?_⟩
      by_cases h : j = T+1
      · rw [h]; exact Int.le_refl _
      · have := hm j (by omega)
        omega

/-- A window starting at or beyond the original fresh boundary. -/
theorem finite_record_charge {s : State} {A : Int} {T n : Nat} (k : Nat)
    (ht : A ≤ (run s T).pos.1)
    (hw : ∀ p : Point, A < p.1 → s.board p = false)
    (h : ¬ Witnessed s (T+n)) :
    ∃ i ≤ T, k*((run s (T+n)).pos.1-(run s i).pos.1).toNat ≤ 2*n + slack k := by
  obtain ⟨i,hi,hm⟩ := directional_record s T
  have hT := hm T (Nat.le_refl _)
  let X := (run s i).pos.1+1
  have hw' : ∀ p : Point, X ≤ p.1 → (run s T).board p = false := by
    have he := west_gap_preserves (X := X) s T (fun j hj => by
      have := hm j (by omega)
      unfold East X
      omega)
    intro p hp
    rw [← he p hp]
    exact hw p (by dsimp [X] at hp;omega)
  have hb := fresh_record_charge k (by dsimp [X];omega) hw' h
  rw [show (run s (T+n)).pos.1+1-X = (run s (T+n)).pos.1-(run s i).pos.1 by
    dsimp [X];omega] at hb
  exact ⟨i,hi,hb⟩

/-- Charge the final excursion past q, then recurse at an earlier record.
Stopping at the first hit of the far edge keeps all charged time in-band. -/
theorem local_toll {s : State} {q A B : Int} {N : Nat}
    (h₀ : s.pos.1 ≤ A) (hw : ∀ p : Point, A < p.1 → s.board p = false)
    (hq : A ≤ q) (he : ∀ j < N, (run s j).pos.1 < B)
    (h : ¬ Witnessed s N) (k : Nat) :
    k * ((run s N).pos.1 - q).toNat ≤ 2*band s A B N + slack k * hits s q N := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases hb : (run s N).pos.1 ≤ q
    · rw [show ((run s N).pos.1 - q).toNat = 0 by omega,Nat.mul_zero]; omega
    obtain ⟨t,ht,hq',hstay⟩ := last_hit (Int.le_trans h₀ hq) (Int.lt_of_not_ge hb)
    obtain ⟨i,hi,hrec⟩ := finite_record_charge (n := N-t) k (by omega : A ≤ (run s t).pos.1)
      hw (by rw [show t+(N-t)=N by omega]; exact h)
    rw [show t+(N-t)=N by omega] at hrec
    have hm : band s A B i + (N-t) ≤ band s A B N := by
      have h1 : band s A B i ≤ band s A B t := mass_mono s _ hi
      have h2 : band s A B t + (N-t) ≤ band s A B N :=
        mass_full (s := s) (f := fun x => decide (A ≤ x ∧ x < B)) (by omega)
          (fun j hj hj' => decide_eq_true ⟨Int.le_trans hq (hstay j hj hj'),he j hj'⟩)
      omega
    have hh : hits s q i + 1 ≤ hits s q N := by
      have h1 : hits s q i ≤ hits s q t := mass_mono s _ hi
      have h2 : hits s q (t+1) ≤ hits s q N := mass_mono s _ (by omega)
      have h3 : hits s q (t+1) = hits s q t + 1 := by simp [hits,mass,hq']
      omega
    have hf := Nat.mul_le_mul_left (slack k) hh
    rw [Nat.mul_add,Nat.mul_one] at hf
    have hsum := Nat.mul_le_mul_left k (show ((run s N).pos.1-q).toNat ≤
        ((run s N).pos.1-(run s i).pos.1).toNat + ((run s i).pos.1-q).toNat by omega)
    rw [Nat.mul_add] at hsum
    have hprev := ih i (by omega) (fun j hj => he j (by omega)) (by
      rintro ⟨u,P,v,hp,hu,hv,hp',hr⟩
      exact h ⟨u,P,v,hp,by omega,hv,hp',hr⟩)
    omega

theorem band_charge {s : State} {q A B : Int} {N : Nat}
    (h₀ : s.pos.1 ≤ A) (hw : ∀ p : Point, A < p.1 → s.board p = false)
    (hq : A ≤ q) (he : B ≤ (run s N).pos.1) (h : ¬ Witnessed s N) (k : Nat) :
    k * (B-q).toNat ≤ 2*band s A B N + slack k * hits s q N := by
  obtain ⟨m,hm,hb,hmn⟩ := least_witness (fun j => B ≤ (run s j).pos.1) N he
  have ht := local_toll (B := B) (N := m) h₀ hw hq
    (fun j hj => Int.lt_of_not_ge (hmn j hj)) (by
      rintro ⟨u,P,v,hp,hu,hv,hp',hr⟩
      exact h ⟨u,P,v,hp,by omega,hv,hp',hr⟩) k
  have h1 : band s A B m ≤ band s A B N := mass_mono _ _ hm
  have h2 : hits s q m ≤ hits s q N := mass_mono _ _ hm
  have h3 := Nat.mul_le_mul_left (slack k) h2
  have h4 := Nat.mul_le_mul_left k (show (B-q).toNat ≤ ((run s m).pos.1-q).toNat by omega)
  omega

end LangtonsAnt.FinitePassage
