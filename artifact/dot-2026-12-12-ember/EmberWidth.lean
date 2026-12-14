import EmberCount

/-!
# Paying for each pair of odd interior layers

Starting just inside the upper two boundary rows, process the
unpaid interior odd layers from the top. A pair costs at least nine
unless both members have just four visits. In that case consume
the next lower layer as well and obtain fourteen for three. In
the last exceptional pair, that lower layer overlaps the boundary
payment; its six visits and the nonempty wall still leave one extra.
-/

namespace LangtonsAnt.OddTransit.Ember
open TwoCellDiagonal Wall
variable {P : Nat} {r : Nat → Bool}

def bonus (W : Int) : Nat := (W-6).toNat / 4

def price (k W : Int) : Int :=
  4*W + 2*(bonus W : Int) + 2*((k - bonus W)%2)

theorem paid (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1) (hw : 4 ≤ layerWidth P r)
    (n : Nat) (hu : botLayer P r+2+2*(n:Int) < topLayer P r) :
    6+4*n+n/2 ≤ tally P r (botLayer P r+2+2*(n:Int)) := by
  have hb := botLayer_odd_of_layer_zero h hz
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hs : n ≤ 1
    · have hd := six h hz (lanes h hz) hw false
      simp only [row,Bool.false_eq_true,↓reduceIte,Int.add_zero] at hd
      have h₁ := one_row P r hb
      have h₂ := add_row P r (t:=botLayer P r) (u:=botLayer P r+2) (by omega) (by omega)
      have h₃ := middle h hz (t:=botLayer P r+2) (by omega) (by omega) n hu
      unfold visits at *
      omega
    let t := botLayer P r+2*(n:Int)
    have et : t = botLayer P r+2*(n:Int) := rfl
    have ht : t%2=1 := by omega
    have h₁ := add_row P r (t:=t-2) (by omega) ht
    have h₂ := add_row P r (t:=t) (u:=t+2) (by omega) (by omega)
    rw [show botLayer P r+2+2*(n:Int)=t+2 by omega]
    have ha := four h hz (by omega) (by omega) ht
    have hd := four h hz (t:=t+2) (by omega) (by omega) (by omega)
    by_cases h₉ : 9 ≤ visits P r t + visits P r (t+2)
    · have hp := ih (n-2) (by omega) (by omega)
      rw [show botLayer P r+2+2*((n-2:Nat):Int) = t-2 by omega] at hp
      omega
    have h₃ := add_row P r (t:=t-4) (u:=t-2) (by omega) (by omega)
    unfold visits at *
    have h₆ := Light.six_four_four h hz hk (by omega) (by omega) ht (by omega) (by omega)
    by_cases hn : n=2
    · obtain ⟨i,hi,he⟩ := exists_botLayer_phase (w:=r) h.period_pos
      have hnz := List.length_pos_of_mem (mem_layerPhases.mpr ⟨hi,he⟩)
      have ho := one_row P r hb
      unfold visits at ho
      rw [show t-4=botLayer P r by omega] at h₃
      omega
    have hp := ih (n-3) (by omega) (by omega)
    rw [show botLayer P r+2+2*((n-3:Nat):Int) = t-4 by omega] at hp
    omega

theorem half_bonus (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1) :
    2*layerWidth P r + bonus (layerWidth P r) ≤ ((P/2 : Nat) : Int) := by
  by_cases hw : layerWidth P r < 6
  · have := Wall.half_price h hz
    unfold bonus;omega
  have ht := topLayer_odd_of_layer_zero h hz
  have hb := botLayer_odd_of_layer_zero h hz
  have ha := six h hz (lanes h hz) (by omega) true
  simp only [row,↓reduceIte,Int.sub_zero] at ha
  let n := (layerWidth P r-6).toNat/2
  have he : botLayer P r+2+2*(n:Int)=topLayer P r-4 := by
    unfold n layerWidth
    unfold layerWidth at hw
    omega
  have hm := paid h hz hk (by omega) n (by omega)
  rw [he] at hm
  have h₃ := add_row P r (t:=topLayer P r-4) (u:=topLayer P r-2) (by omega) (by omega)
  have h₄ := add_row P r (t:=topLayer P r-2) (by omega) ht
  have h₅ := tally_le P r (topLayer P r)
  unfold visits at *
  unfold n at hm
  unfold bonus
  unfold layerWidth at *
  omega

private theorem rounding (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (h₀ : 4*layerWidth P r + 2*bonus (layerWidth P r) ≤ (P:Int)) :
    price (wordDrift P r).1 (layerWidth P r) ≤ (P:Int) := by
  have := period_ledger h hz
  have := wake_parity h hz
  unfold price
  omega

theorem aligned_price (h : ConsistentWord P r)
    (hz : layer (wordDrift P r) = 0) (hk : 2 ≤ (wordDrift P r).1) :
    price (wordDrift P r).1 (layerWidth P r) ≤ (P:Int) := by
  apply rounding h hz
  have := half_bonus h hz hk
  omega

theorem linear_of_price {W k : Int} (he : W%2=0) (hp : price k W ≤ (P:Int)) :
    9*W ≤ 2*(P:Int)+8 := by
  unfold price bonus at hp
  omega

theorem physical_price 
    {s : State} {T : Nat} {v : Point} (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : 0 < v.1.natAbs) (he : v.1.natAbs = v.2.natAbs) :
    ∃ W, DiagonalFrame.Exact s T v W ∧ W%2=0 ∧ price v.1.natAbs W ≤ (P:Int) ∧
      9*W ≤ 2*(P:Int)+8 := by
  obtain ⟨w,hw,hd,hwW⟩ :=
    DiagonalFrame.aligned hf h (DiagonalFrame.positive h hx) hx rfl he.symm
  have hz : layer (wordDrift P w) = 0 := by simp [hd,layer,weight];omega
  have hk := lanes hw hz
  rw [hd] at hk
  have hp := aligned_price hw hz (by rw [hd]; simp at hk ⊢;omega)
  rw [hd] at hp
  have hev := layerWidth_even_of_layer_zero hw hz
  exact ⟨_,hwW,hev,hp,linear_of_price hev hp⟩

/-- The original word need not have positive horizontal drift. Realize
    it and compare its extreme phases to the physical span theorem. -/
theorem word_price (h : ConsistentWord P r)
    (hz : layer (wordDrift P r) = 0) :
    price (wordDrift P r).1 (layerWidth P r) ≤ (P:Int) := by
  have hk := lanes h hz
  have he : (wordDrift P r).1.natAbs=(wordDrift P r).2.natAbs := by
    unfold layer weight at hz;omega
  have hn : (wordDrift P r).1 ≠ (wordDrift P r).2 := by
    unfold layer weight at hz;omega
  obtain ⟨s,hf,hh,hr⟩ := h.realizable h.period_pos
  obtain ⟨W,hw,_,hp,_⟩ := physical_price hf hh (by omega) he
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

end LangtonsAnt.OddTransit.Ember
