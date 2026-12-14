import TwelveRaisedPassage

/-!
# A one-column raised passage at distance seventeen

The raw roof may be B+14 on X. Starting at X+1 the first
vertical contact with B+13 cannot occur; the ceiling there
need therefore only be checked at B+13.
-/

namespace LangtonsAnt.Twelve.Energy.Raised
open DiagonalStrip EastExcursionReplay

def Padded17 : Prop :=
  ∃ n k extras : Nat, ∃ rows : Nat → Item, ∃ target : Hints,
    Padded n k extras rows target ∧ 0<n ∧ 0<extras ∧ (rows 0).q=17 ∧
      (rows 0).z=0 ∧ (rows 0).top.testBit 0=true

private theorem first_far {s : State} {x : Int} {N : Nat}
    (hw : s.pos.1 < x) (hr : x ≤ (run s N).pos.1) :
    ∃ t, t ≤ N ∧ (run s t).pos.1 = x ∧ (run s t).dir = .east ∧
      ∀ i, i < t → (run s i).pos.1 < x := by
  obtain ⟨t,ht,hx,hm⟩ := least_witness (fun i => x ≤ (run s i).pos.1) N hr
  cases t with
  | zero => rw [run_zero] at hx;omega
  | succ t =>
    have h := eastEntry_positions (cut:=x-1) (s:=s) (t:=t)
      ⟨by have := hm t (by omega);omega,by omega⟩
    exact ⟨t+1,ht,by omega,h.2.2,fun i hi => Int.lt_of_not_ge (hm i hi)⟩

private theorem upper_trim {s : State} {X B : Int} {T : Nat}
    (hw : s.pos.1 < X) (fresh : ∀ p : Point, X ≤ p.1 → s.board p = false)
    (ha : (B+1)%2 = axisParity s) (hend : (run s T).dir=.east)
    (hu : ∀ i, i ≤ T → X ≤ (run s i).pos.1 → weight (run s i).pos ≤ B+13)
    (i : Nat) (hi : i ≤ T) (hx : X ≤ (run s i).pos.1) :
    weight (run s i).pos ≤ B+12 := by
  have hbound := hu i hi hx
  by_cases hne : weight (run s i).pos ≠ B+13
  · omega
  obtain ⟨u,hui,⟨hux,huw⟩,hprev⟩ := least_witness
    (fun j => X ≤ (run s j).pos.1 ∧ weight (run s j).pos = B+13) i ⟨hx,by omega⟩
  have hp := ha.trans (axisParity_run s u).symm
  have hd : (run s u).dir.horizontal = false := by
    unfold axisParity at hp
    cases h : (run s u).dir.horizontal
    · rfl
    rw [h] at hp
    simp at hp
    omega
  have hlt : u<T := by
    have hne : u≠T := by intro h;subst u;rw [hend] at hd;contradiction
    omega
  have hwhite : (run s u).board (run s u).pos=false := by
    suffices aux : ∀ k, k ≤ u → (run s k).board (run s u).pos = false from aux u (by omega)
    intro k hk
    induction k with
    | zero => rw [run_zero];exact fresh _ hux
    | succ k ih =>
      have hneq : (run s u).pos ≠ (run s k).pos := by
        intro he
        exact hprev k (by omega) (by rw [←he];exact ⟨hux,huw⟩)
      exact (flip_other _ hneq).trans (ih (by omega))
  cases hd' : (run s u).dir <;> rw [hd'] at hd
  · have hm : (run s (u+1)).pos = move (run s u).pos .east := by
      change move _ (turn ((run s u).board (run s u).pos) (run s u).dir) = _
      rw [hwhite,hd']; rfl
    have h := hu (u+1) hlt (by rw [hm];simp only [move];omega)
    rw [hm] at h
    unfold weight at h huw
    simp only [move] at h
    omega
  · contradiction
  · cases u with
    | zero => rw [run_zero] at hux; omega
    | succ u =>
      have hm : (run s (u+1)).pos = move (run s u).pos .south := by rw [←hd'];rfl
      rw [hm] at hux huw
      have h := hu u (by omega) hux
      unfold weight at h huw
      simp only [move] at huw
      omega
  · contradiction

theorem window (data : Padded17) {s : State} {X B : Int} {N : Nat}
    (hwest : s.pos.1 < X-4) (fresh : ∀ p : Point, X-4 ≤ p.1 → s.board p=false)
    (axis : (B+1)%2=axisParity s)
    (floor : ∀ i, i≤N → X-5 ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+17 →
      B ≤ weight (run s i).pos)
    (cap : ∀ i, i≤N → (run s i).pos.1=X → weight (run s i).pos ≤ B+14)
    (roof : ∀ i, i≤N → X < (run s i).pos.1 → (run s i).pos.1 ≤ X+17 →
      weight (run s i).pos ≤ B+13)
    (reach : X+17 ≤ (run s N).pos.1) :
    ∃ j, j ≤ N ∧ Subband.Embedded 13 B (run s j) := by
  obtain ⟨T,hT,hx,hd,hm⟩ := first_far (by omega) reach
  have hbound (i : Nat) (hi : i ≤ T) : (run s i).pos.1 ≤ X+17 := by
    by_cases e : i=T
    · subst i;omega
    have := hm i (by omega)
    omega
  have htop := upper_trim (X:=X+1) (by omega) (fun p h => fresh p (by omega)) axis hd
    (fun i hi hx => roof i (by omega) (by omega) (hbound i hi))
  obtain ⟨n,k,extras,rows,target,h,hn,hex,hq,hz,hw⟩ := data
  obtain ⟨j,hj,hs⟩ := passage (N:=T) h hn hex hz hw hwest fresh axis
    (fun i hi he _ => ⟨floor i (by omega) he (hbound i hi),cap i (by omega),
      fun hu => htop i hi (by omega)⟩) (by rw [hq];omega)
  exact ⟨j,by omega,hs⟩

#print axioms window
end LangtonsAnt.Twelve.Energy.Raised
