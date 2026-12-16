import BrinkPassage
import TiltTrim

namespace LangtonsAnt.Oblique.Brink
open Twelve.Energy.Brink Tilt EastExcursionReplay

variable {s : State} {X Y : Int} {t q : Nat} {upper : Bool}

/-- To exclude a first low contact at x, the raw floor is needed only
at x-1. The earlier same-column and eastern visits are in the ribbon.
An incoming south step would turn west on white and violate that floor. -/
theorem first_low (h0 : s.pos.1 < X-5)
    (hf : ∀ p : Point, X-5 ≤ p.1 → s.board p=false)
    (ha : Y%2 = axisParity s)
    (hx : X-5 ≤ (run s t).pos.1)
    (hl : ∀ i, (run s i).pos.1 = (run s t).pos.1-1 → Y ≤ weight (run s i).pos)
    (hc : Clean s (Y+1) t) : Y+1 ≤ weight (run s t).pos := by
  by_cases hu : weight (run s t).pos ≤ Y
  · have hfirst (j : Nat) (hj : j < t) : (run s j).pos ≠ (run s t).pos := by
      intro he
      have h := hc j hj (by rw [he]; omega)
      rw [he] at h
      omega
    have hwhite : (run s t).board (run s t).pos = false := by
      rw [untouched hfirst,hf _ hx]
    cases t with
    | zero => rw [run_zero] at hx; omega
    | succ t =>
      have hm : (run s (t+1)).pos = move (run s t).pos (run s (t+1)).dir := rfl
      have hdir : (run s (t+1)).dir = .south := by
        have hp := hc t (by omega)
        have he := hl t
        have hv : weight (run s (t+1)).pos = Y → (run s (t+1)).dir.horizontal = false :=
          fun h => edge_axis (o:=false) ha (.inl h)
        rw [hm] at hp he hu hv
        cases hd : (run s (t+1)).dir <;> rw [hd] at hp he hu hv <;>
          simp [weight,move,Direction.horizontal] at hp he hu hv <;> first | rfl | omega
      have hnext : (run s (t+1+1)).pos = move (run s (t+1)).pos .west := by
        change move _ (turn ((run s (t+1)).board (run s (t+1)).pos) (run s (t+1)).dir) = _
        rw [hwhite,hdir]
        rfl
      have h := hl (t+1+1) (by rw [hnext];rfl)
      rw [hnext] at h
      simp only [weight,move] at h hu
      omega
  · omega

theorem high (h0 : s.pos.1 < X) (hf : ∀ p : Point, X ≤ p.1 → s.board p=false)
    (ha : Y%2 = axisParity s) (hx : X ≤ (run s t).pos.1)
    (hr : ∀ i, ((run s i).pos.1 = (run s t).pos.1 ∨
      (run s i).pos.1 = (run s t).pos.1+1) → weight (run s i).pos ≤ Y+14) :
    weight (run s t).pos ≤ Y+13 := by
  have hh := hr t (.inl rfl)
  by_cases he : weight (run s t).pos = Y+14
  · obtain ⟨i,_,hp,hfirst⟩ := least_witness (fun j => (run s j).pos=(run s t).pos) t rfl
    have hwhite : (run s i).board (run s i).pos=false := by
      rw [hp,untouched hfirst,hf _ hx]
    have hv := edge_axis (o:=false) (t:=i) (B:=Y+14) (s:=s) (by omega) (.inl (by rw [hp]; exact he))
    cases i with
    | zero => rw [run_zero] at hp; rw [hp] at h0; omega
    | succ i =>
      cases hd : (run s (i+1)).dir <;> rw [hd] at hv
      · have hm : (run s (i+1+1)).pos = move (run s t).pos .east := by
          change move _ (turn ((run s (i+1)).board (run s (i+1)).pos) (run s (i+1)).dir) = _
          rw [hwhite,hd,hp]
          rfl
        have h := hr (i+1+1) (.inr (by rw [hm];rfl))
        rw [hm] at h
        simp only [weight,move] at he h
        omega
      · contradiction
      · have hm : (run s t).pos = move (run s i).pos .south := by rw [←hp,←hd];rfl
        have h := hr i (.inl (by rw [hm];rfl))
        rw [hm] at he
        simp only [weight,move] at he h
        omega
      · contradiction
  · omega

theorem boundary (h0 : s.pos.1 < X-5)
    (hf : ∀ p : Point, X-5 ≤ p.1 → s.board p=false)
    (ha : Y%2 = axisParity s)
    (hl : ∀ i, X-6 ≤ (run s i).pos.1 → (upper = true ∨ (run s i).pos.1 ≤ X+q-2) →
      Y ≤ weight (run s i).pos)
    (hr : ∀ i, X ≤ (run s i).pos.1 → (upper = false ∨ (run s i).pos.1 ≤ X+q) →
      weight (run s i).pos ≤ Y+14) :
    Boundary upper s X (Y+1) q := by
  constructor
  · intro i hx hi
    exact first_low h0 hf ha hx (fun j hj => hl j (by omega) (hi.imp_right (by omega)))
  · intro i hx hi
    have hh := high (X:=X) (by omega) (fun p hp => hf p (by omega)) ha hx
      (fun j hj => hr j (by omega) (hi.imp_right (by omega)))
    omega

#print axioms boundary
end LangtonsAnt.Oblique.Brink
