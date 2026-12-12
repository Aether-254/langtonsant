import S121LayerCap

/-!
# Exact radius-two extremal flow ledger

The two directions across each cut have equal traffic. At the very first
inner layer the white phases are exactly the ones that use a wall port.
On the second inner layer the odd-layer port identity is exact as well:
if the wall has a visits, the first inner layer has b black phases, the
second inner layer has r wall-facing white bounces and colour deficit d,
the first two inward flows are q₁ = a+b, q₂+4r = 3q₁+d.
-/

namespace LangtonsAnt.S120

open DiagonalMultipleLanes TwoCellDiagonal

variable {P i m : Nat} {w : Nat → Bool}

def above (w : Nat → Bool) (L : Int) (i : Nat) : Bool :=
  decide (L < layer (wordPos w i))

theorem crossing_at_step (w : Nat → Bool) (L : Int) (i : Nat) :
    (hit (leave 1 w L i) : Int) + hit (above w L i) =
      (hit (leave (-1) w (L+1) i) : Int) + hit (above w L (i+1)) := by
  have hp : layer (wordPos w (i+1)) = layer (wordPos w i) + layerDelta (outDir w i) :=
    layer_move _ _
  unfold leave onLayer above
  by_cases hi : layer (wordPos w i) = L
  · rw [hi] at hp
    cases hd : outDir w i <;> rw [hd] at hp <;>
      simp [layerDelta, hi, hp, hit] <;> (split <;> first | omega | (split <;> first | omega | (split <;> omega)))
  · by_cases hj : layer (wordPos w i) = L+1
    · rw [hj] at hp
      cases hd : outDir w i <;> rw [hd] at hp <;>
        simp [layerDelta, hj, hp, hit] <;> (split <;> first | omega | (split <;> first | omega | (split <;> omega)))
    · have hc : L < layer (wordPos w i) ↔ L < layer (wordPos w (i+1)) := by
        cases hd : outDir w i <;> rw [hd] at hp <;> simp only [layerDelta] at hp <;> omega
      rw [show decide (L < layer (wordPos w i)) =
        decide (L < layer (wordPos w (i+1))) from Bool.eq_iff_iff.mpr (by simpa using hc)]
      simp [hi, hj, hit]

theorem crossing_prefix (w : Nat → Bool) (L : Int) (n : Nat) :
    (counted n (leave 1 w L) : Int) + hit (above w L 0) =
      (counted n (leave (-1) w (L+1)) : Int) + hit (above w L n) := by
  rw [counted_tot, counted_tot]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tot_succ, tot_succ]
    have hs := crossing_at_step w L n
    omega

theorem crossing_balance (hv : layer (wordDrift P w) = 0) (L : Int) :
    counted P (leave 1 w L) = counted P (leave (-1) w (L+1)) := by
  have h := crossing_prefix w L P
  have he : above w L P = above w L 0 := by
    unfold above
    change decide (L < layer (wordDrift P w)) = decide (L < 0)
    rw [hv]
  rw [he] at h
  omega

theorem arrive_eq_leave (h : ConsistentWord P w)
    (hv : layer (wordDrift P w) = 0) (d L : Int) :
    counted P (arrive d w (L+d)) = counted P (leave d w L) :=
  Nat.le_antisymm (arrive_prev h hv d L) (leave_next h hv d L)

def flow (t : Bool) (P : Nat) (w : Nat → Bool) (L : Int) : Nat :=
  counted P (leave (sgn t) w L)

theorem flow_arrive (t : Bool) (h : ConsistentWord P w)
    (hv : layer (wordDrift P w) = 0) (L : Int) :
    counted P (arrive (-sgn t) w L) = flow t P w L := by
  cases t
  · change counted P (arrive (-1) w L) = counted P (leave 1 w L)
    have he := arrive_eq_leave h hv (-1) (L+1)
    rw [show L+1+(-1) = L by omega] at he
    exact he.trans (crossing_balance hv L).symm
  · change counted P (arrive 1 w L) = counted P (leave (-1) w L)
    have he := arrive_eq_leave h hv 1 (L-1)
    have hb := crossing_balance hv (L-1)
    rw [show L-1+1 = L by omega] at he hb
    exact he.trans hb

theorem flow_bound_iff (t : Bool) (h : ConsistentWord P w)
    (hv : layer (wordDrift P w) = 0) (L : Int) (a : Nat) :
    CutBound t P w L a ↔ flow t P w L ≤ a := by
  unfold CutBound
  rw [flow_arrive t h hv L]
  exact ⟨fun h => h.1, fun h => ⟨h,h⟩⟩

theorem flow_outer (t : Bool) (h : ConsistentWord P w)
    (hv : layer (wordDrift P w) = 0) (L : Int) :
    counted P (arrive (sgn t) w (L+sgn t)) = flow t P w L ∧
      counted P (leave (-sgn t) w (L+sgn t)) = flow t P w L := by
  refine ⟨arrive_eq_leave h hv _ _, ?_⟩
  have he := arrive_eq_leave h hv (-sgn t) (L+sgn t)
  rw [show L+sgn t+(-sgn t) = L by omega] at he
  exact he.symm.trans (flow_arrive t h hv L)

theorem wall_flow (t : Bool) (h : ConsistentWord P w) (hv : layer (wordDrift P w) = 0) :
    flow t P w (wall t P w) = counted P (onLayer w (wall t P w)) := by
  unfold flow
  rw [counted_tot, counted_tot]
  apply tot_eq
  intro i hi
  unfold leave
  cases ho : onLayer w (wall t P w) i
  · rfl
  · have hd := (wall_spec t h hv hi (of_decide_eq_true ho)).2.1
    rw [hd]
    cases t <;> rfl

/-- At the first inner layer, black cannot use either of the wall ports. -/
theorem first_inner_white_exact (t : Bool) (h : ConsistentWord P w)
    (hv : layer (wordDrift P w) = 0) :
    counted P (colored w (wall t P w + sgn t) false) =
      2 * counted P (onLayer w (wall t P w)) := by
  let L := wall t P w + sgn t
  have hp := flow_outer t h hv (wall t P w)
  rw [wall_flow t h hv] at hp
  have he : counted P (colored w L false) =
      counted P (arrive (sgn t) w L) + counted P (leave (-sgn t) w L) := by
    rw [counted_tot, counted_tot, counted_tot, tot_add]
    apply tot_eq
    intro i hi
    unfold arrive leave colored outDir
    cases ho : onLayer w L i
    · rfl
    · have hl : layer (wordPos w i) = L := of_decide_eq_true ho
      have hw := wall_odd t h hv
      have he : L % 2 = 0 := by cases t <;> simp [L, sgn] at * <;> omega
      have ha := inDir_horizontal_eq w i
      rw [hl, he] at ha
      have hdw : inDir w i = vIn t → turn (w i) (inDir w i) ≠ hOut t := by
        intro hd hh
        exact no_double_wall t h hv hi hl hd hh
      cases t <;> cases hd : inDir w i <;> cases hw' : w i <;>
        rw [hd] at ha hdw <;> rw [hw'] at hdw <;>
        first | contradiction | rfl |
          exact False.elim (hdw rfl rfl)
  change counted P (colored w L false) = _
  rw [he, hp.1, hp.2]
  omega

/-- Exact boundary-to-first-inner flow transfer. -/
theorem first_inner_flow_exact (t : Bool) (h : ConsistentWord P w)
    (hv : layer (wordDrift P w) = 0) :
    flow t P w (wall t P w + sgn t) =
      counted P (onLayer w (wall t P w)) + counted P (colored w (wall t P w + sgn t) true) := by
  let L := wall t P w + sgn t
  have hp := flow_outer t h hv (wall t P w)
  rw [wall_flow t h hv] at hp
  have hc := split_color P w L
  have ho := split_departures t P w L
  have hw := first_inner_white_exact t h hv
  change flow t P w L = _
  unfold flow
  dsimp only [L] at hc ho ⊢
  omega

/-- Exact signed transfer at every odd receiving layer. Unlike the coarse
bound, this identity keeps both the colour deficit and the actual bounces. -/
theorem odd_flow_exact (t : Bool) (h : ConsistentWord P w)
    (hv : layer (wordDrift P w) = 0) (L : Int) (he : (L+sgn t)%2 = 1) :
    flow t P w (L+sgn t) + 4 * counted P (bounce t w (L+sgn t)) +
        counted P (colored w (L+sgn t) true) =
      3 * flow t P w L + counted P (colored w (L+sgn t) false) := by
  have hp := flow_outer t h hv L
  have hc := split_color P w (L+sgn t)
  have ho := split_departures t P w (L+sgn t)
  have hb := odd_black_ports t P w he
  unfold flow at hp ⊢
  omega

theorem second_inner_flow_exact (t : Bool) (h : ConsistentWord P w)
    (hv : layer (wordDrift P w) = 0) :
    flow t P w (wall t P w+2*sgn t) + 4*counted P (bounce t w (wall t P w+2*sgn t)) +
        counted P (colored w (wall t P w+2*sgn t) true) =
      3 * (counted P (onLayer w (wall t P w)) + counted P (colored w (wall t P w + sgn t) true)) +
        counted P (colored w (wall t P w+2*sgn t) false) := by
  have hh := odd_flow_exact t h hv (wall t P w+sgn t) (by
    have ho := wall_odd t h hv
    omega)
  rw [show wall t P w+sgn t+sgn t = wall t P w+2*sgn t by omega,
    first_inner_flow_exact t h hv] at hh
  exact hh


/-- Per-direction traffic across the cut at distance k inward from the wall.
For k=0 the cut touches the wall itself. -/
def wallFlow (t : Bool) (P : Nat) (w : Nat → Bool) (k : Nat) : Nat :=
  flow t P w (wall t P w + (k : Int)*sgn t)

theorem wallFlow_zero (t : Bool) (h : ConsistentWord P w) (hv : layer (wordDrift P w) = 0) :
    wallFlow t P w 0 = counted P (onLayer w (wall t P w)) := by
  simpa [wallFlow] using wall_flow t h hv

theorem wallFlow_one (t : Bool) (h : ConsistentWord P w) (hv : layer (wordDrift P w) = 0) :
    wallFlow t P w 1 = wallFlow t P w 0 + counted P (colored w (wall t P w + sgn t) true) := by
  rw [wallFlow_zero t h hv]
  simpa [wallFlow] using first_inner_flow_exact t h hv

theorem wallFlow_two (t : Bool) (h : ConsistentWord P w) (hv : layer (wordDrift P w) = 0) :
    wallFlow t P w 2 + 4*counted P (bounce t w (wall t P w+2*sgn t)) +
        counted P (colored w (wall t P w+2*sgn t) true) =
      3 * wallFlow t P w 1 + counted P (colored w (wall t P w+2*sgn t) false) := by
  rw [wallFlow_one t h hv, wallFlow_zero t h hv]
  exact second_inner_flow_exact t h hv

theorem wallFlow_three (t : Bool) (h : ConsistentWord P w) (hv : layer (wordDrift P w) = 0) :
    wallFlow t P w 3 ≤ 3 * wallFlow t P w 2 := by
  let L := wall t P w + 2*sgn t
  have hw := wall_odd t h hv
  have hb := (flow_bound_iff t h hv L (wallFlow t P w 2)).mpr (Nat.le_refl _)
  have he : (L+sgn t)%2 = 0 := by dsimp [L]; cases t <;> simp [sgn] at * <;> omega
  have hx := (even_step h hv hb he).2
  have heq : wall t P w + 3*sgn t = L+sgn t := by dsimp [L]; omega
  unfold wallFlow flow
  change counted P (leave (sgn t) w (wall t P w + 3*sgn t)) ≤ _
  rwa [heq]

theorem wallFlow_four (t : Bool) (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) :
    wallFlow t P w 4 ≤ 9 * wallFlow t P w 2 + m := by
  have hv : layer (wordDrift P w) = 0 := by rw [hd, layer_diagDrift]
  let L := wall t P w + 3*sgn t
  have hw := wall_odd t h hv
  have hb := (flow_bound_iff t h hv L (3*wallFlow t P w 2)).mpr (wallFlow_three t h hv)
  have he : (L+sgn t)%2 = 1 := by dsimp [L]; omega
  have hx := (odd_step h hm hd hb he).2
  have heq : wall t P w + 4*sgn t = L+sgn t := by dsimp [L]; omega
  have hg : wallFlow t P w 4 ≤ 3 * (3 * wallFlow t P w 2) + m -
      4 * counted P (bounce t w (L + sgn t)) := by
    unfold wallFlow flow
    change counted P (leave (sgn t) w (wall t P w + 4*sgn t)) ≤ _
    rwa [heq]
  omega

theorem wallFlow_eq_opposite (hv : layer (wordDrift P w) = 0) {s j : Nat}
    (hs : topLayer P w - botLayer P w = s) (hj : j < s) :
    wallFlow false P w j = wallFlow true P w (s-1-j) := by
  unfold wallFlow flow
  simp [wall, sgn]
  rw [show topLayer P w + -((s-1-j : Nat) : Int) = botLayer P w + j + 1 by omega]
  exact crossing_balance hv _

/-- Counting only outbound east moves eliminates the five other cuts
and gives a drift-sensitive bound. -/
theorem east_le_odd_flow (h : ConsistentWord P w) (hv : layer (wordDrift P w) = 0)
    {s : Nat} (hs : topLayer P w - botLayer P w = s) :
    counted P (east w) ≤
      tot s (fun j => if j%2=1 then wallFlow false P w j else 0) := by
  let f := fun i (j : Nat) => hit (eastAt w (botLayer P w + j) i)
  rw [counted_tot]
  refine Nat.le_trans (m := tot P (fun i => tot s (f i))) ?_ ?_
  · apply tot_le
    intro i hi
    cases he : east w i
    · exact Nat.zero_le _
    · have ha := east_even he
      have ht : topLayer P w % 2 = 1 := wall_odd true h hv
      have hlo := botLayer_le_layer (w := w) hi
      have hhi := layer_le_topLayer (w := w) hi
      let j := (layer (wordPos w i) - botLayer P w).toNat
      have hj : j < s := by dsimp [j]; omega
      have hl : layer (wordPos w i) = botLayer P w + j := by dsimp [j]; omega
      have heq : hit true = f i j := by simp [f, eastAt, onLayer, hl, he]
      rw [heq]
      exact le_tot hj
  · rw [tot_swap]
    apply tot_le
    intro j _
    split
    · simp only [wallFlow, wall, Bool.false_eq_true, ↓reduceIte, sgn, Int.mul_one, flow]
      rw [counted_tot]
      apply tot_le
      intro i _
      cases he : east w i
      · simp [f, eastAt, he, hit]
      · have hd' : outDir w i = .east := of_decide_eq_true he
        simp [f, eastAt, leave, he, hd', layerDelta]
    · rename_i hn
      have hbot : botLayer P w % 2 = 1 := wall_odd false h hv
      have heq : tot P (fun i => f i j) = tot P (fun _ => 0) := by
        apply tot_eq
        intro i _
        cases he : east w i
        · simp [f, eastAt, he, hit]
        · have hev := east_even he
          have hne : layer (wordPos w i) ≠ botLayer P w + j := by omega
          simp [f, eastAt, onLayer, hne, hit]
      rw [heq, tot_const, Nat.mul_zero]
      exact Nat.zero_le _

theorem oddFlow_sum_ten (f : Nat → Nat) :
    tot 10 (fun j => if j%2=1 then f j else 0) = f 1 + f 3 + f 5 + f 7 + f 9 := by
  rw [tot, show List.range 10 = [0,1,2,3,4,5,6,7,8,9] by decide +kernel]
  simp [Nat.add_assoc]

/-- Span-ten bound with exact observed outer cut flows. Positive drift
makes the two boundary contributions asymmetric (eastward departures
originate on alternating layers). -/
theorem span_ten_profile_cap (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) (hs : topLayer P w - botLayer P w = 10) :
    P + 2*m ≤ 4 * (wallFlow false P w 1 + 3*wallFlow false P w 2 +
      10*wallFlow true P w 2 + wallFlow true P w 0 + m) := by
  have hv : layer (wordDrift P w) = 0 := by rw [hd, layer_diagDrift]
  have he := east_le_odd_flow h hv (s := 10) hs
  rw [oddFlow_sum_ten, wallFlow_eq_opposite hv hs (j := 5) (by decide),
    wallFlow_eq_opposite hv hs (j := 7) (by decide),
    wallFlow_eq_opposite hv hs (j := 9) (by decide)] at he
  change counted P (east w) ≤ wallFlow false P w 1 + wallFlow false P w 3 +
    wallFlow true P w 4 + wallFlow true P w 2 + wallFlow true P w 0 at he
  have hlo := wallFlow_three false h hv
  have hhi := wallFlow_four true h hm hd
  have ht := east_period h hd
  omega

/-- The cap tightens even without the exact colour deficit, since a wall
may have fewer than m occupied lanes and additional bounces are possible. -/
theorem span_ten_extremal_slack_cap (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) (hs : topLayer P w - botLayer P w = 10) :
    P ≤ 72*wallFlow false P w 0 + 204*wallFlow true P w 0 + 54*m := by
  have hv : layer (wordDrift P w) = 0 := by rw [hd, layer_diagDrift]
  have hlo := (first_inner false h hv).2
  have hblo := (second_inner false h hm hd).2
  have hbhi := (second_inner true h hm hd).2
  have hb := span_ten_profile_cap h hm hd hs
  rw [wallFlow_zero true h hv] at hb
  rw [wallFlow_zero false h hv, wallFlow_zero true h hv]
  change wallFlow false P w 1 ≤ 3*counted P (onLayer w (wall false P w)) at hlo
  change wallFlow false P w 2 ≤ 5*counted P (onLayer w (wall false P w)) + m at hblo
  change wallFlow true P w 2 ≤ 5*counted P (onLayer w (wall true P w)) + m at hbhi
  omega


/-- Radius-two cut saturation forces an exact port and colour profile. -/
def SaturatedRim (t : Bool) (m P : Nat) (w : Nat → Bool) : Prop :=
  wallFlow t P w 0 = m ∧ wallFlow t P w 1 = 3*m ∧
  counted P (bounce t w (wall t P w+2*sgn t)) = m ∧
  counted P (colored w (wall t P w+2*sgn t) true) = 4*m ∧
  counted P (colored w (wall t P w+2*sgn t) false) = 5*m

theorem saturated_radius_two (t : Bool) (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) (he : wallFlow t P w 2 = 6*m) :
    SaturatedRim t m P w := by
  have hv : layer (wordDrift P w) = 0 := by rw [hd, layer_diagDrift]
  have ho := wall_odd t h hv
  have h0 := wall_le_m t h hm hd
  have h1 : wallFlow t P w 1 ≤ 3*counted P (onLayer w (wall t P w)) := by
    simpa [wallFlow, flow] using (first_inner t h hv).2
  have h2 := (second_inner t h hm hd).2
  change wallFlow t P w 2 ≤ _ at h2
  have hr := wall_le_bounces t h hv
  have hw := white_le_black_add_m h hm hd (wall t P w+2*sgn t)
  have h3 := wallFlow_two t h hv
  have hp := odd_black_ports t P w (L := wall t P w+2*sgn t) (by omega)
  have hOut := flow_outer t h hv (wall t P w+sgn t)
  rw [show wall t P w+sgn t+sgn t = wall t P w+2*sgn t by omega] at hOut
  rw [hOut.1, hOut.2] at hp
  have hf : wallFlow t P w 1 = flow t P w (wall t P w+sgn t) := by simp [wallFlow]
  rw [← hf] at hp
  simp only [SaturatedRim, wallFlow_zero t h hv]
  omega

theorem extreme_cuts_le (t : Bool) (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) :
    wallFlow t P w 0 ≤ m ∧ wallFlow t P w 1 ≤ 3*m ∧ wallFlow t P w 2 ≤ 6*m :=
  by
    refine ⟨?_, ?_, ?_⟩
    · simpa [wallFlow, flow, flowCoeff] using (flow_bound t h hm hd 0).2
    · simpa only [wallFlow, flow, flowCoeff] using (flow_bound t h hm hd 1).2
    · simpa only [wallFlow, flow, flowCoeff] using (flow_bound t h hm hd 2).2

theorem span_ten_near_cap_rims (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) (hs : topLayer P w - botLayer P w = 10)
    (hnear : 330*m < P+12) :
    SaturatedRim false m P w ∧ SaturatedRim true m P w := by
  obtain ⟨_,hb1,hb2⟩ := extreme_cuts_le false h hm hd
  obtain ⟨ht0,_,ht2⟩ := extreme_cuts_le true h hm hd
  have hh := span_ten_profile_cap h hm hd hs
  exact ⟨saturated_radius_two false h hm hd (by omega),
    saturated_radius_two true h hm hd (by omega)⟩

/-- The canonical rotated highway has the narrower observed cut profile
on both sides. The bound is derived from the three cut observations, not
from arithmetic on the known period. -/
theorem stdHighwaySE_outer_profile :
    (∀ t, wallFlow t 104 stdHighwaySE 0 = 2 ∧ wallFlow t 104 stdHighwaySE 1 = 5 ∧
      wallFlow t 104 stdHighwaySE 2 = 4) ∧
    104 ≤ 240 := by
  have hd : wordDrift 104 stdHighwaySE = diagDrift 2 := stdHighwaySE_drift
  have hs : topLayer 104 stdHighwaySE - botLayer 104 stdHighwaySE = 10 := by
    rw [stdHighwaySE_topLayer, stdHighwaySE_botLayer]
    decide
  have h0 : ∀ t, wallFlow t 104 stdHighwaySE 0 = 2 ∧ wallFlow t 104 stdHighwaySE 1 = 5 ∧
      wallFlow t 104 stdHighwaySE 2 = 4 := by
    intro t
    cases t
    · unfold wallFlow wall
      simp only [Bool.false_eq_true, ↓reduceIte, stdHighwaySE_botLayer]
      decide +kernel
    · unfold wallFlow wall
      simp only [↓reduceIte, stdHighwaySE_topLayer]
      decide +kernel
  refine ⟨h0, ?_⟩
  have hb := span_ten_profile_cap stdHighwaySE_consistent (by decide : 0 < 2) hd hs
  rw [(h0 false).2.1, (h0 false).2.2, (h0 true).2.2, (h0 true).1] at hb
  omega

end LangtonsAnt.S120
