import TenCrossing

/-!
Remove the parity hypothesis from the finite crossing test. On a fresh
vertical rim, the very first visit would have to read black. This is
impossible as long as its two neighbours in time remain in the band.
-/
namespace LangtonsAnt.WidthTen

/-- Whiteness is only needed in this eastern half-strip. No hypothesis on
the infinite board outside the strip is used, even in the conclusion. -/
def ClearBand (s : State) (X B H : Int) : Prop :=
  ∀ p : Point, X ≤ p.1 → B ≤ weight p → weight p ≤ H → s.board p = false

def BandGuard (s : State) (X B H : Int) (N : Nat) : Prop :=
  ∀ j, j ≤ N → X-1 ≤ (run s j).pos.1 →
    B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ H

/-- All visits in a finite column interval before the specified time,
including any earlier retreat and re-entry, must respect the band. -/
def RectangleGuard (s : State) (X Y B H : Int) (N : Nat) : Prop :=
  ∀ j, j ≤ N → X-1 ≤ (run s j).pos.1 → (run s j).pos.1 ≤ Y →
    B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ H

private theorem adjacent_column (s : State) (i : Nat) :
    (run s i).pos.1 ≤ (run s (i+1)).pos.1 + 1 ∧
    (run s (i+1)).pos.1 ≤ (run s i).pos.1 + 1 := by
  rw [run_add]
  have := crossing_displacement (run s i) 1
  omega

private theorem vertical_rim_black {X B H : Int} {s : State} {N j : Nat}
    (hw : s.pos.1 < X) (hg : BandGuard s X B H N) (hj : j < N)
    (hx : X ≤ (run s j).pos.1)
    (hr : weight (run s j).pos = B ∨ weight (run s j).pos = H)
    (hp : weight (run s j).pos % 2 = axisParity s) : readColor s j = true := by
  have hh : (run s j).dir.horizontal = false := by
    have h := hp.trans (axisParity_run s j).symm
    unfold axisParity at h
    cases hd : (run s j).dir.horizontal
    · rfl
    · rw [hd] at h
      change weight (run s j).pos % 2 = (weight (run s j).pos + 1) % 2 at h
      omega
  cases j with
  | zero => rw [run_zero] at hx; omega
  | succ i =>
    have hprev := hg i (by omega) (by have := adjacent_column s i; omega)
    have hnext := hg (i+1+1) (by omega) (by have := adjacent_column s (i+1); omega)
    have h₁ : weight (run s (i+1)).pos = weight (run s i).pos + WhiteBarrier.dy (run s (i+1)).dir :=
      WhiteBarrier.move_y _ _
    have h₂ : weight (run s (i+1+1)).pos =
        weight (run s (i+1)).pos + WhiteBarrier.dy (turn (readColor s (i+1)) (run s (i+1)).dir) :=
      WhiteBarrier.move_y _ _
    rw [h₂] at hnext
    cases hd : (run s (i+1)).dir <;> rw [hd] at hh h₁ hnext <;>
      cases hc : readColor s (i+1) <;>
      simp [-run_succ,hc,Direction.horizontal,turn,Direction.left,Direction.right,
        WhiteBarrier.dy] at hh h₁ hnext ⊢ <;> omega

/-- The last instant is excluded: no outgoing step has yet been checked. -/
theorem no_fresh_vertical_rim {X B H : Int} {s : State} {N j : Nat}
    (hw : s.pos.1 < X) (hb : ClearBand s X B H)
    (hg : BandGuard s X B H N) (hj : j < N)
    (hx : X ≤ (run s j).pos.1)
    (hr : weight (run s j).pos = B ∨ weight (run s j).pos = H) :
    weight (run s j).pos % 2 ≠ axisParity s := by
  intro hp
  let p := (run s j).pos
  have hlevel := hg j (by omega) (by omega)
  have keep (i : Nat) (hi : i ≤ j) : (run s i).board p = false := by
    induction i with
    | zero => exact hb p hx hlevel.1 hlevel.2
    | succ i ih =>
      by_cases he : p = (run s i).pos
      · have hcol := vertical_rim_black hw hg (by omega : i < N) (he ▸ hx) (he ▸ hr) (he ▸ hp)
        have hwhite := ih (by omega)
        rw [he] at hwhite
        unfold readColor at hcol
        rw [hwhite] at hcol
        contradiction
      · change flip (run s i).board (run s i).pos p = false
        rw [flip_other _ he]
        exact ih (by omega)
  have hcol := vertical_rim_black hw hg hj hx hr hp
  have hwhite : readColor s j = false := keep j (Nat.le_refl _)
  rw [hwhite] at hcol
  contradiction

private theorem finite_first (f : Nat → Int) (Y : Int) (N : Nat) (h : Y ≤ f N) :
    ∃ m, m ≤ N ∧ Y ≤ f m ∧ ∀ i, i < m → f i < Y := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases he : ∃ j, j < N ∧ Y ≤ f j
    · obtain ⟨j,hj,h'⟩ := he
      obtain ⟨m,hm,hy,hle⟩ := ih j hj h'
      exact ⟨m,by omega,hy,hle⟩
    · exact ⟨N,Nat.le_refl _,h,fun i hi => by
        have : ¬ Y ≤ f i := fun h => he ⟨i,hi,h⟩
        omega⟩

theorem first_rectangle {s : State} {X Y B H : Int} {N : Nat}
    (hw : s.pos.1 < X) (hxy : X ≤ Y)
    (hg : RectangleGuard s X Y B H N) (he : Y ≤ (run s N).pos.1) :
    ∃ M, M < N ∧ Y-1 ≤ (run s M).pos.1 ∧ BandGuard s X B H (M+1) := by
  obtain ⟨m,hm,hx,hmin⟩ := finite_first (fun j => (run s j).pos.1) Y N he
  cases m with
  | zero => change Y ≤ s.pos.1 at hx; omega
  | succ m =>
    have h := hmin m (by omega)
    have h' := adjacent_column s m
    refine ⟨m,by omega,by omega,?_⟩
    intro i hi hlow
    apply hg i (by omega) hlow
    by_cases heq : i = m+1
    · subst i; omega
    · have := hmin i (by omega); omega

theorem local_eleven_to_ten {X B : Int} {s : State} {M : Nat}
    (hw : s.pos.1 < X) (hb : ClearBand s X B (B+11))
    (hg : BandGuard s X B (B+11) (M+1)) :
    ∃ D, (D = B ∨ D = B+1) ∧ (D+1)%2 = axisParity s ∧
      CellMask (X+1) D s.board 0 ∧ Corridor s (X+1) D M := by
  have hmask (D : Int) (hd : D = B ∨ D = B+1) : CellMask (X+1) D s.board 0 := by
    intro p hx hl hu
    simp [hb p (by omega) (by omega) (by omega)]
  have hp : 0 ≤ axisParity s ∧ axisParity s ≤ 1 := by unfold axisParity; omega
  by_cases ha : (B+1)%2 = axisParity s
  · refine ⟨B,Or.inl rfl,ha,hmask _ (Or.inl rfl),?_⟩
    intro j hj hx
    have h := hg j (by omega) (by omega)
    by_cases he : weight (run s j).pos = B+11
    · have hn := no_fresh_vertical_rim hw hb hg (by omega : j < M+1) (by omega) (Or.inr he)
      omega
    · omega
  · refine ⟨B+1,Or.inr rfl,by omega,hmask _ (Or.inr rfl),?_⟩
    intro j hj hx
    have h := hg j (by omega) (by omega)
    by_cases he : weight (run s j).pos = B
    · have hn := no_fresh_vertical_rim hw hb hg (by omega : j < M+1) (by omega) (Or.inl he)
      omega
    · omega

/-- For k=217: initially white eastern half-strip of twelve levels,
trajectory confined only while X−1 ≤ x ≤ X+222 through the crossing
time N. Neither axis parity, finite support nor future control is needed. -/
theorem rectangle_eleven_standard {D : Row → Prop} {X B : Int} {s : State} {N k : Nat}
    (hr : Roster D) (hu : TimedRight D k)
    (hw : s.pos.1 < X) (hb : ClearBand s X B (B+11))
    (hg : RectangleGuard s X (X + k + 5) B (B+11) N)
    (he : X + k + 5 ≤ (run s N).pos.1) :
    ∃ T, StandardHighwayFrom s T (2,-2) := by
  obtain ⟨M,_,hm,hguard⟩ := first_rectangle hw (by omega) hg he
  obtain ⟨b,_,ha,hmask,h⟩ := local_eleven_to_ten hw hb hguard
  exact finite_crossing_standard hr hu (by omega) hmask ha h (by omega)

theorem rectangle_eleven_seed {D : Row → Prop} {X B : Int} {s : State} {N k : Nat}
    (hr : Roster D) (hu : TimedRight D k)
    (hw : s.pos.1 < X) (hb : ClearBand s X B (B+11))
    (hg : RectangleGuard s X (X + k + 5) B (B+11) N)
    (he : X + k + 5 ≤ (run s N).pos.1) :
    ∃ b j, (b = B ∨ b = B+1) ∧ j < N ∧ AtSeed b (run s j) := by
  obtain ⟨M,hM,hm,hguard⟩ := first_rectangle hw (by omega) hg he
  obtain ⟨b,hb',ha,hmask,h⟩ := local_eleven_to_ten hw hb hguard
  obtain ⟨j,hj,hs⟩ := finite_crossing_seed hr hu (by omega) hmask ha h (by omega)
  exact ⟨b,j,hb',by omega,hs⟩

/-- The same finite conclusion holds on thirteen levels if both rims
carry a vertical axis. -/
theorem rectangle_vertical_twelve_standard {D : Row → Prop} {X B : Int} {s : State} {N k : Nat}
    (hr : Roster D) (hu : TimedRight D k)
    (hw : s.pos.1 < X) (hb : ClearBand s X B (B+12))
    (ha : B % 2 = axisParity s)
    (hg : RectangleGuard s X (X + k + 5) B (B+12) N)
    (he : X + k + 5 ≤ (run s N).pos.1) :
    ∃ T, StandardHighwayFrom s T (2,-2) := by
  obtain ⟨M,_,hm,hguard⟩ := first_rectangle hw (by omega) hg he
  have hmask : CellMask (X+1) (B+1) s.board 0 := by
    intro p hx hl hh
    simp [hb p (by omega) (by omega) (by omega)]
  have h : Corridor s (X+1) (B+1) M := by
    intro j hj hx
    have hlevel := hguard j (by omega) (by omega)
    by_cases hrim : weight (run s j).pos = B ∨ weight (run s j).pos = B+12
    · have := no_fresh_vertical_rim hw hb hguard (by omega : j < M+1) (by omega) hrim
      omega
    · omega
  exact finite_crossing_standard hr hu (by omega) hmask (by omega) h (by omega)

def Seen (s : State) (X Y : Int) (N i : Nat) : Prop :=
  i ≤ N ∧ X-1 ≤ (run s i).pos.1 ∧ (run s i).pos.1 ≤ Y

private theorem sampled_minimum (f : Nat → Int) (P : Nat → Prop) (N : Nat) :
    (∀ i, i ≤ N → ¬ P i) ∨
    ∃ i, i ≤ N ∧ P i ∧ ∀ j, j ≤ N → P j → f i ≤ f j := by
  induction N with
  | zero =>
    by_cases h : P 0
    · exact Or.inr ⟨0,by omega,h,fun j hj _ => by rw [show j=0 by omega]; omega⟩
    · exact Or.inl (fun i hi => by rwa [show i=0 by omega])
  | succ n ih =>
    rcases ih with h | ⟨i,hi,hp,hmin⟩
    · by_cases hx : P (n+1)
      · refine Or.inr ⟨n+1,by omega,hx,?_⟩
        intro j hj hj'
        by_cases he : j = n+1
        · rw [he]; omega
        · exact (h j (by omega) hj').elim
      · refine Or.inl ?_
        intro j hj
        by_cases he : j = n+1
        · rwa [he]
        · exact h j (by omega)
    · by_cases hnew : P (n+1) ∧ f (n+1) < f i
      · refine Or.inr ⟨n+1,by omega,hnew.1,?_⟩
        intro j hj hj'
        by_cases he : j = n+1
        · rw [he]; omega
        · have := hmin j (by omega) hj'; omega
      · refine Or.inr ⟨i,by omega,hp,?_⟩
        intro j hj hj'
        by_cases he : j = n+1
        · subst j; exact Int.not_lt.mp (fun hh => hnew ⟨hj',hh⟩)
        · exact hmin j (by omega) hj'

/-- No level offset has to be guessed. It is enough for the sampled
levels in the indicated finite column window to have diameter ≤ 11. -/
theorem rectangle_diameter_standard {D : Row → Prop} {X : Int} {s : State} {N k : Nat}
    (hr : Roster D) (hu : TimedRight D k)
    (hw : s.pos.1 < X) (hb : ∀ p : Point, X ≤ p.1 → s.board p = false)
    (he : X + k + 5 ≤ (run s N).pos.1)
    (hd : ∀ i j, Seen s X (X+k+5) N i → Seen s X (X+k+5) N j →
      weight (run s j).pos ≤ weight (run s i).pos + 11) :
    ∃ T, StandardHighwayFrom s T (2,-2) := by
  have hband : ∃ B, RectangleGuard s X (X+k+5) B (B+11) N := by
    rcases sampled_minimum (fun j => weight (run s j).pos)
      (fun j => X-1 ≤ (run s j).pos.1 ∧ (run s j).pos.1 ≤ X+k+5) N with h | ⟨i,hi,hp,hmin⟩
    · exact ⟨0,fun j hj hl hh => (h j hj ⟨hl,hh⟩).elim⟩
    · exact ⟨weight (run s i).pos,fun j hj hl hh =>
        ⟨hmin j hj ⟨hl,hh⟩,hd i j ⟨hi,hp⟩ ⟨hj,hl,hh⟩⟩⟩
  obtain ⟨B,hg⟩ := hband
  exact rectangle_eleven_standard hr hu hw (fun p hx _ _ => hb p hx) hg he

/-- Every nonstandard eastward first passage through a fresh slab has two
visits differing by at least twelve diagonal levels inside that slab. -/
theorem nonstandard_rectangle_gap {D : Row → Prop} {X : Int} {s : State} {N k : Nat}
    (hr : Roster D) (hu : TimedRight D k)
    (hw : s.pos.1 < X) (hb : ∀ p : Point, X ≤ p.1 → s.board p = false)
    (he : X + k + 5 ≤ (run s N).pos.1)
    (hn : ¬∃ T, StandardHighwayFrom s T (2,-2)) :
    ∃ i j, Seen s X (X+k+5) N i ∧ Seen s X (X+k+5) N j ∧
      weight (run s i).pos + 12 ≤ weight (run s j).pos := by
  apply Classical.byContradiction
  intro h
  apply hn
  apply rectangle_diameter_standard hr hu hw hb he
  intro i j hi hj
  have : ¬ weight (run s i).pos + 12 ≤ weight (run s j).pos := fun hh => h ⟨i,j,hi,hj,hh⟩
  omega

#print axioms rectangle_eleven_standard
#print axioms rectangle_eleven_seed
#print axioms rectangle_vertical_twelve_standard
#print axioms nonstandard_rectangle_gap

end LangtonsAnt.WidthTen
