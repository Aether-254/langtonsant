import TwelveAsymPassage
import TwelveEnergyFinal

/-!
# The asymmetric crossing certificate and both parities at distance 17

The western five-column margin only needs a floor. The top may be
raised by one when it has vertical parity: a first visit there would
either arrive from above or immediately turn east out of the strip.
At the first far-edge hit the arrival is horizontal, so no extra
lookahead column is required even in the other parity.
-/

namespace LangtonsAnt.Twelve.Energy.Certified
open DiagonalStrip EastExcursionReplay

theorem asymmetric {s : State} {X B : Int} {N : Nat}
    (hwest : s.pos.1 < X-4) (fresh : ∀ p : Point, X-4 ≤ p.1 → s.board p=false)
    (axis : (B+1)%2=axisParity s)
    (band : ∀ i, i≤N → X-5 ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+17 →
      B ≤ weight (run s i).pos ∧ (X ≤ (run s i).pos.1 → weight (run s i).pos ≤ B+12))
    (reach : X+17 ≤ (run s N).pos.1) :
    ∃ j, j ≤ N ∧ Subband.Embedded 13 B (run s j) := by
  obtain ⟨hn,hq,hz,hw⟩ := initial
  have h : Rated size budget rows target := allRows
  exact Sloped.passage h hn hz hw hwest fresh axis
    (fun i hi hx hx' => band i hi hx (by rw [hq] at hx';exact hx'))
    (by rw [hq];exact reach)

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

/-- With aligned lower wall, only x≥X needs the upper bound B+13. -/
theorem asymmetric_thirteen {s : State} {X B : Int} {N : Nat}
    (hwest : s.pos.1 < X-4) (fresh : ∀ p : Point, X-4 ≤ p.1 → s.board p=false)
    (axis : (B+1)%2=axisParity s)
    (floor : ∀ i, i≤N → X-5 ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+17 →
      B ≤ weight (run s i).pos)
    (roof : ∀ i, i≤N → X ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+17 →
      weight (run s i).pos ≤ B+13)
    (reach : X+17 ≤ (run s N).pos.1) :
    ∃ j, j ≤ N ∧ Subband.Embedded 13 B (run s j) := by
  obtain ⟨T,hT,hx,hd,hm⟩ := first_far (by omega) reach
  have hbound (i : Nat) (hi : i ≤ T) : (run s i).pos.1 ≤ X+17 := by
    by_cases e : i=T
    · subst i;omega
    have := hm i (by omega)
    omega
  have htop := upper_trim (X:=X) (by omega) (fun p h => fresh p (by omega)) axis hd
    (fun i hi hx => roof i (by omega) hx (hbound i hi))
  obtain ⟨j,hj,hs⟩ := asymmetric hwest fresh axis
    (fun i hi hw he => ⟨floor i (by omega) hw he,htop i hi⟩) (Int.le_of_eq hx.symm)
  exact ⟨j,by omega,hs⟩

private theorem lower_trim {s : State} {X B : Int} {T : Nat}
    (hw : s.pos.1 < X) (fresh : ∀ p : Point, X ≤ p.1 → s.board p = false)
    (ha : B%2 = axisParity s) (hend : (run s T).dir=.east)
    (hu : ∀ i, i ≤ T → X-1 ≤ (run s i).pos.1 → B ≤ weight (run s i).pos)
    (i : Nat) (hi : i ≤ T) (hx : X ≤ (run s i).pos.1) :
    B+1 ≤ weight (run s i).pos := by
  have hbound := hu i hi (by omega)
  by_cases hne : weight (run s i).pos ≠ B
  · omega
  obtain ⟨u,hui,⟨hux,huw⟩,hprev⟩ := least_witness
    (fun j => X ≤ (run s j).pos.1 ∧ weight (run s j).pos = B) i ⟨hx,by omega⟩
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
  · cases u with
    | zero => rw [run_zero] at hux; omega
    | succ u =>
      have hm : (run s (u+1)).pos = move (run s u).pos .north := by rw [←hd'];rfl
      rw [hm] at hux huw
      have h := hu u (by omega) (by simp only [move] at hux;omega)
      unfold weight at h huw
      simp only [move] at huw
      omega
  · contradiction
  · have hm : (run s (u+1)).pos = move (run s u).pos .west := by
      change move _ (turn ((run s u).board (run s u).pos) (run s u).dir) = _
      rw [hwhite,hd']; rfl
    have h := hu (u+1) hlt (by rw [hm];simp only [move];omega)
    rw [hm] at h
    unfold weight at h huw
    simp only [move] at h
    omega
  · contradiction

/-- With the other parity, the bottom needs one extra observation
column for the first white south-to-west turn. -/
theorem asymmetric_thirteen_dual {s : State} {X B : Int} {N : Nat}
    (hwest : s.pos.1 < X-5) (fresh : ∀ p : Point, X-5 ≤ p.1 → s.board p=false)
    (axis : B%2=axisParity s)
    (floor : ∀ i, i≤N → X-6 ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+17 →
      B ≤ weight (run s i).pos)
    (roof : ∀ i, i≤N → X ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+17 →
      weight (run s i).pos ≤ B+13)
    (reach : X+17 ≤ (run s N).pos.1) :
    ∃ j, j ≤ N ∧ Subband.Embedded 13 (B+1) (run s j) := by
  obtain ⟨T,hT,hx,hd,hm⟩ := first_far (by omega) reach
  have hbound (i : Nat) (hi : i ≤ T) : (run s i).pos.1 ≤ X+17 := by
    by_cases e : i=T
    · subst i;omega
    have := hm i (by omega)
    omega
  have hbot := lower_trim (X:=X-5) hwest fresh axis hd
    (fun i hi hx => floor i (by omega) (by omega) (hbound i hi))
  obtain ⟨j,hj,hs⟩ := asymmetric (X:=X) (B:=B+1) (by omega) (fun p h => fresh p (by omega))
    (by omega) (fun i hi hw he => ⟨hbot i hi hw,fun h => by
      have := roof i (by omega) h he
      omega⟩) (Int.le_of_eq hx.symm)
  exact ⟨j,by omega,hs⟩

/-- A detector at span thirteen and advance 17 with no parity input. -/
theorem standard_thirteen {s : State} {X B : Int} {N : Nat}
    (hwest : s.pos.1 < X-5) (fresh : ∀ p : Point, X-5 ≤ p.1 → s.board p=false)
    (floor : ∀ i, i≤N → X-6 ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+17 →
      B ≤ weight (run s i).pos)
    (roof : ∀ i, i≤N → X ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+17 →
      weight (run s i).pos ≤ B+13)
    (reach : X+17 ≤ (run s N).pos.1) : ∃ T, StandardHighwayFrom s T (2,-2) := by
  have done {C : Int} {j : Nat} (he : Subband.Embedded 13 C (run s j)) :
      ∃ T, StandardHighwayFrom s T (2,-2) := by
    obtain ⟨u,hu⟩ := Subband.embedded_standard he
    exact ⟨j+u,WidthTen.standard_of_suffix hu⟩
  by_cases ha : (B+1)%2=axisParity s
  · obtain ⟨j,_,hj⟩ := asymmetric_thirteen (X:=X) (by omega) (fun p h => fresh p (by omega))
      ha (fun i hi hx he => floor i hi (by omega) he) roof reach
    exact done hj
  have : 0 ≤ axisParity s ∧ axisParity s ≤ 1 := by unfold axisParity;omega
  obtain ⟨j,_,hj⟩ := asymmetric_thirteen_dual hwest fresh (by omega) floor roof reach
  exact done hj

#print axioms asymmetric
#print axioms asymmetric_thirteen
#print axioms asymmetric_thirteen_dual
#print axioms standard_thirteen
end LangtonsAnt.Twelve.Energy.Certified

