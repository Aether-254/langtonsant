import SparkWall

/-!
# Summing the odd-row charges

An internal face charge on the left of one inequality occurs on the
right of the adjacent inequality. The resulting telescoping estimate
has just two end terms, paid for by the two wall pairs.
-/
namespace LangtonsAnt.OddTransit.Spark
open TwoCellDiagonal Wall Light
variable {P : Nat} {r : Nat → Bool} {t : Int}

def surcharge (W : Int) : Nat := (W-6).toNat / 2

def price (k W : Int) : Int :=
  4*W + 2*(surcharge W : Int) + 2*((k - surcharge W)%2)

theorem telescope (ok : Checked) (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1) (hl : botLayer P r < t) (ho : t%2=1)
    (n : Nat) (hu : t+2*(n:Int)+2 < topLayer P r) :
    10*n + 2*tally P r t + send P r (t+2*(n:Int)) true + send P r (t+2) false ≤
      2*tally P r (t+2*(n:Int)) + send P r t true + send P r (t+2*(n:Int)+2) false := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := ih (by omega)
    let u := t+2*(n:Int)
    have he : u = t+2*(n:Int) := rfl
    have hc := local_charge ok h hz hk (t:=u+2) (by omega) (by omega) (by omega)
    rw [show u+2-2=t+2*(n:Int) by omega] at hc
    have ha := add_row P r (t:=t+2*(n:Int)) (u:=u+2) (by omega) (by omega)
    rw [show t+2*((n+1:Nat):Int) = u+2 by omega]
    change 10*n + 2*tally P r t + send P r (t+2*(n:Int)) true + send P r (t+2) false ≤
      2*tally P r (t+2*(n:Int)) + send P r t true + send P r (u+2) false at hp
    omega

theorem half_surcharge (ok : Checked) (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1) :
    2*layerWidth P r + surcharge (layerWidth P r) ≤ ((P/2 : Nat) : Int) := by
  by_cases hw : layerWidth P r < 6
  · have := Wall.half_price h hz
    unfold surcharge;omega
  have ht := topLayer_odd_of_layer_zero h hz
  have hb := botLayer_odd_of_layer_zero h hz
  have h₆ := end_charge h hz (by omega) true
  have h₀ := end_charge h hz (by omega) false
  simp only [row,Bool.false_eq_true,↓reduceIte,Int.sub_zero,Int.add_zero,
    Bool.not_true,Bool.not_false] at h₀ h₆
  have h₁ := one_row P r hb
  have h₂ := add_row P r (t:=botLayer P r) (u:=botLayer P r+2) (by omega) (by omega)
  let n := (layerWidth P r-6).toNat/2
  have eq : botLayer P r+2+2*(n:Int)=topLayer P r-4 := by
    unfold n layerWidth
    unfold layerWidth at hw
    omega
  have hm := telescope ok h hz hk (t:=botLayer P r+2) (by omega) (by omega) n (by omega)
  rw [eq,show topLayer P r-4+2=topLayer P r-2 by omega] at hm
  have h₃ := add_row P r (t:=topLayer P r-4) (u:=topLayer P r-2) (by omega) (by omega)
  have h₄ := add_row P r (t:=topLayer P r-2) (by omega) ht
  have h₅ := tally_le P r (topLayer P r)
  unfold visits at *
  unfold n at hm
  unfold surcharge
  unfold layerWidth at *
  omega

private theorem rounding (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (h₀ : 4*layerWidth P r + 2*surcharge (layerWidth P r) ≤ (P:Int)) :
    price (wordDrift P r).1 (layerWidth P r) ≤ (P:Int) := by
  have := period_ledger h hz
  have := wake_parity h hz
  unfold price
  omega

theorem aligned_price (ok : Checked) (h : ConsistentWord P r)
    (hz : layer (wordDrift P r) = 0) (hk : 2 ≤ (wordDrift P r).1) :
    price (wordDrift P r).1 (layerWidth P r) ≤ (P:Int) := by
  apply rounding h hz
  have := half_surcharge ok h hz hk
  omega

theorem linear_of_price {W k : Int} (he : W%2=0) (hp : price k W ≤ (P:Int)) :
    5*W ≤ (P:Int)+6 := by
  unfold price surcharge at hp
  omega

theorem physical_price (ok : Checked)
    {s : State} {T : Nat} {v : Point} (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : 0 < v.1.natAbs) (he : v.1.natAbs = v.2.natAbs) :
    ∃ W, DiagonalFrame.Exact s T v W ∧ W%2=0 ∧ price v.1.natAbs W ≤ (P:Int) ∧
      5*W ≤ (P:Int)+6 := by
  obtain ⟨w,hw,hd,hwW⟩ :=
    DiagonalFrame.aligned hf h (DiagonalFrame.positive h hx) hx rfl he.symm
  have hz : layer (wordDrift P w) = 0 := by simp [hd,layer,weight];omega
  have hk := lanes hw hz
  rw [hd] at hk
  have hp := aligned_price ok hw hz (by rw [hd]; simp at hk ⊢;omega)
  rw [hd] at hp
  have hev := layerWidth_even_of_layer_zero hw hz
  exact ⟨_,hwW,hev,hp,linear_of_price hev hp⟩

/-- The original word need not have positive horizontal drift. Realize
    it and compare its extreme phases to the physical span theorem. -/
theorem word_price (ok : Checked) (h : ConsistentWord P r)
    (hz : layer (wordDrift P r) = 0) :
    price (wordDrift P r).1 (layerWidth P r) ≤ (P:Int) := by
  have hk := lanes h hz
  have he : (wordDrift P r).1.natAbs=(wordDrift P r).2.natAbs := by
    unfold layer weight at hz;omega
  have hn : (wordDrift P r).1 ≠ (wordDrift P r).2 := by
    unfold layer weight at hz;omega
  obtain ⟨s,hf,hh,hr⟩ := h.realizable h.period_pos
  obtain ⟨W,hw,_,hp,_⟩ := physical_price ok hf hh (by omega) he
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
  unfold price surcharge at hp
  unfold surcharge layerWidth
  omega

end LangtonsAnt.OddTransit.Spark
