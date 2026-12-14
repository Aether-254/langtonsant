import LightBridge
import WallPrice

/-!
# A 13-for-three clock on the odd rows

Two wall bonuses pay for the terminal pairs. Each disjoint triple
of remaining odd rows contributes at least thirteen visits. This is
a slope improvement, not just an additive increase at fixed width.
-/

namespace LangtonsAnt.OddTransit.Light
open TwoCellDiagonal Wall
variable {P : Nat} {r : Nat → Bool}

def bonus (W : Int) : Nat := (W-6).toNat / 6

def price (k W : Int) : Int :=
  4*W + 2*(bonus W : Int) + 2*((k - bonus W)%2)

theorem middle_thirteen (hs : scan [] 4 = true) (h : ConsistentWord P r)
    (hz : layer (wordDrift P r) = 0) (hk : 2 ≤ (wordDrift P r).1)
    {t : Int} (ht : botLayer P r ≤ t) (ho : t%2=1)
    (n : Nat) (hu : t+6*(n:Int) < topLayer P r) :
    tally P r t + 13*n ≤ tally P r (t+6*(n:Int)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := ih (by omega)
    let u := t+6*(n:Int)
    have hu₁ : u+2 < topLayer P r := by unfold u;omega
    have hu₂ : botLayer P r < u+2 := by unfold u;omega
    have hu₃ : u+2+4 < topLayer P r := by unfold u;omega
    have hu₄ : (u+2)%2=1 := by unfold u;omega
    have ha := add_row P r (t:=u) (by omega) hu₄
    have hb := add_row P r (t:=u+2) (u:=u+2+2) (by omega) (by omega)
    have hc := add_row P r (t:=u+2+2) (u:=u+2+4) (by omega) (by omega)
    have hr := triple hs h hz hk hu₂ hu₃ hu₄
    rw [show t+6*((n+1:Nat):Int) = u+2+4 by unfold u;omega]
    change tally P r t + 13*n ≤ tally P r u at hp
    unfold visits at *
    omega

theorem half_bonus (hs : scan [] 4 = true) (h : ConsistentWord P r)
    (hz : layer (wordDrift P r) = 0) (hk : 2 ≤ (wordDrift P r).1) :
    2*layerWidth P r + bonus (layerWidth P r) ≤ ((P/2 : Nat) : Int) := by
  by_cases hw : layerWidth P r < 6
  · have := Wall.half_price h hz
    unfold bonus;omega
  have ht := topLayer_odd_of_layer_zero h hz
  have hb := botLayer_odd_of_layer_zero h hz
  have ha := six h hz (lanes h hz) (by omega) true
  have hd := six h hz (lanes h hz) (by omega) false
  simp only [row,Bool.false_eq_true,↓reduceIte,Int.sub_zero,Int.add_zero] at ha hd
  have h₁ := one_row P r hb
  have h₂ := add_row P r (t:=botLayer P r) (u:=botLayer P r+2) (by omega) (by omega)
  let n := bonus (layerWidth P r)
  let B := botLayer P r+2+6*(n:Int)
  have hlt : B < topLayer P r - 2 := by
    unfold B n bonus
    unfold layerWidth at *
    omega
  have hm := middle_thirteen hs h hz hk (t:=botLayer P r+2) (by omega) (by omega) n
    (by change B < topLayer P r;omega)
  change tally P r (botLayer P r+2) + 13*n ≤ tally P r B at hm
  have h₃ := bridge h hz (B:=B) (U:=topLayer P r - 2)
    (by unfold B;omega) (by omega) (by unfold B;omega) (by omega) hlt
  have h₄ := add_row P r (t:=topLayer P r - 2) (by omega) ht
  have h₅ := tally_le P r (topLayer P r)
  change 2*layerWidth P r + (n:Int) ≤ ((P/2:Nat):Int)
  unfold visits at *
  have he : B=botLayer P r+2+6*(n:Int) := rfl
  unfold layerWidth
  omega

private theorem rounding (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (h₀ : 4*layerWidth P r + 2*bonus (layerWidth P r) ≤ (P:Int)) :
    price (wordDrift P r).1 (layerWidth P r) ≤ (P:Int) := by
  have := period_ledger h hz
  have := wake_parity h hz
  unfold price
  omega

theorem aligned_price (hs : scan [] 4 = true) (h : ConsistentWord P r)
    (hz : layer (wordDrift P r) = 0) (hk : 2 ≤ (wordDrift P r).1) :
    price (wordDrift P r).1 (layerWidth P r) ≤ (P:Int) := by
  apply rounding h hz
  have := half_bonus hs h hz hk
  omega

theorem linear_of_price {W k : Int} (he : W%2=0) (hp : price k W ≤ (P:Int)) :
    13*W ≤ 3*(P:Int)+10 := by
  unfold price bonus at hp
  omega

theorem physical_of_scan (hs : scan [] 4 = true)
    {s : State} {T : Nat} {v : Point} (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : 0 < v.1.natAbs) (he : v.1.natAbs = v.2.natAbs) :
    ∃ W, DiagonalFrame.Exact s T v W ∧ W%2=0 ∧ price v.1.natAbs W ≤ (P:Int) ∧
      13*W ≤ 3*(P:Int)+10 := by
  obtain ⟨w,hw,hd,hwW⟩ :=
    DiagonalFrame.aligned hf h (DiagonalFrame.positive h hx) hx rfl he.symm
  have hz : layer (wordDrift P w) = 0 := by simp [hd,layer,weight];omega
  have hk := lanes hw hz
  rw [hd] at hk
  have hp := aligned_price hs hw hz (by rw [hd]; simp at hk ⊢;omega)
  rw [hd] at hp
  have hev := layerWidth_even_of_layer_zero hw hz
  exact ⟨_,hwW,hev,hp,linear_of_price hev hp⟩

/-- The original word need not have positive horizontal drift. Realize
    it and compare its extreme phases to the physical span theorem. -/
theorem price_of_scan (hs : scan [] 4 = true) (h : ConsistentWord P r)
    (hz : layer (wordDrift P r) = 0) :
    price (wordDrift P r).1 (layerWidth P r) ≤ (P:Int) := by
  have hk := lanes h hz
  have he : (wordDrift P r).1.natAbs=(wordDrift P r).2.natAbs := by
    unfold layer weight at hz;omega
  have hn : (wordDrift P r).1 ≠ (wordDrift P r).2 := by
    unfold layer weight at hz;omega
  obtain ⟨s,hf,hh,hr⟩ := h.realizable h.period_pos
  obtain ⟨W,hw,_,hp,_⟩ := physical_of_scan hs hf hh (by omega) he
  have hwrd : (fun i => readColor s (0+i)) = repeatWord P r := by
    funext i
    rw [Nat.zero_add,hr];rfl
  have hdir : s.dir=.north := by
    have ht := UnitDiagonal.wordDrift_of_highway hh
    rw [hwrd,repeatWord_drift,run_zero] at ht
    have hx := congrArg Prod.fst ht
    have hy := congrArg Prod.snd ht
    cases hsd : s.dir <;> simp [hsd,inverseRotation,rotatePoint] at hx hy ⊢ <;> omega
  have e (i : Nat) (hi : i < P) :
      DiagonalFrame.transverse (wordDrift P r) (run s (0+i)).pos =
        layer (wordPos r i) + layer s.pos := by
    have ha := DiagonalFrame.aligned_wordPos s 0 i
    rw [hwrd,run_zero,hdir] at ha
    have hw' : wordPos (repeatWord P r) i = wordPos r i :=
      congrArg Prod.fst (repeatWord_trace r (Nat.le_of_lt hi))
    rw [hw'] at ha
    have het (p : Point) : DiagonalFrame.transverse (wordDrift P r) p = layer p := by
      unfold DiagonalFrame.transverse
      rw [ite_eq_right hn];rfl
    rw [het,ha]
    simp [layer,weight,negPoint,addPoint,rotatePoint,inverseRotation];omega
  obtain ⟨i,hi,ei⟩ := exists_topLayer_phase (w:=r) h.period_pos
  obtain ⟨j,hj,ej⟩ := exists_botLayer_phase (w:=r) h.period_pos
  have hspan := hw.diff (Nat.zero_le (0+i)) (Nat.zero_le (0+j))
  rw [e i hi,e j hj,ei,ej] at hspan
  apply rounding h hz
  unfold price bonus at hp
  unfold bonus layerWidth
  omega

end LangtonsAnt.OddTransit.Light
