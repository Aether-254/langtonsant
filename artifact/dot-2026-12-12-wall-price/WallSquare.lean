import OddLedger
import DiagonalMultipleLanes

/-!
# A singleton wall forces at least five visits two rows in

The same proof works on either wall. Rotate the local compass by half
a turn for the lower wall. All cell comparisons and first returns use
the translation quotient, so the argument includes period seams.
-/
namespace LangtonsAnt.OddTransit.Wall
open TwoCellDiagonal DiagonalMultipleLanes
variable {P : Nat} {r : Nat → Bool} {b : Bool} {i : Nat}

def row (P : Nat) (r : Nat → Bool) (b : Bool) (n : Int) : Int :=
  if b then topLayer P r - n else botLayer P r + n

def north (b : Bool) : Direction := if b then .north else .south
def east  (b : Bool) : Direction := if b then .east else .west
def south (b : Bool) : Direction := if b then .south else .north
def west  (b : Bool) : Direction := if b then .west else .east

/-- A single phase on the chosen wall. -/
structure Single (P : Nat) (r : Nat → Bool) (b : Bool) (i : Nat) : Prop where
  word : ConsistentWord P r
  zero : layer (wordDrift P r) = 0
  lanes : 2 ≤ (wordDrift P r).1.natAbs
  phase : i < P
  level : layer (wordPos r i) = row P r b 0
  only : ∀ j, j < P → layer (wordPos r j) = row P r b 0 → j = i

private theorem square (d : Direction) (q : Point) :
    UnitDiagonal.FirstReturn q [d,d.right,d.right.right,d.right.right.right] := by
  apply (UnitDiagonal.firstReturn_iff _ _).mpr
  constructor
  · cases d <;> apply Prod.ext <;> simp [UnitDiagonal.walk,Direction.right,move] <;> omega
  · intro n h₀ h₁
    have hn : n = 1 ∨ n = 2 ∨ n = 3 := by simp at h₁; omega
    intro he
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    rcases hn with rfl | rfl | rfl <;> cases d <;>
      simp [UnitDiagonal.walk, Direction.right, move] at hx hy <;> omega

private theorem square_rank {j k l m : Nat} (h : ConsistentWord P r) (hi : i < P)
    (h₁ : nextPhase P i = j) (h₂ : nextPhase P j = k)
    (h₃ : nextPhase P k = l) (h₄ : nextPhase P l = m)
    (d : Direction) (d₀ : outDir r i = d) (d₁ : outDir r j = d.right)
    (d₂ : outDir r k = d.right.right) (d₃ : outDir r l = d.right.right.right) :
    Drift.stableRank P r m = Drift.stableRank P r i + 1 :=
  four_step_return_rank rfl h.2.1 hi h₁ h₂ h₃ h₄ _ _ _ _ d₀ d₁ d₂ d₃ (square d)

private theorem next_cell {j : Nat} {p : Point} {d : Direction} (hi : i < P)
    (hs : nextPhase P i = j) (ho : outDir r i = d)
    (hc : Drift.SameClass (wordDrift P r) (wordPos r i) p) :
    Drift.SameClass (wordDrift P r) (wordPos r j) (move p d) := by
  subst j d
  exact (Drift.successor_class rfl hi).trans ((Drift.sameClass_move_iff _ _ _ _).mpr hc)

private theorem adjacent {v p q : Point} (hk : 2 ≤ v.1.natAbs)
    (he : p.1 - q.1 = 1 ∨ p.1 - q.1 = -1) : ¬Drift.SameClass v p q := by
  rintro ⟨n, rfl⟩
  simp only [addPoint, scalePoint] at he
  have hd : v.1 ∣ 1 := by
    rcases he with he | he
    · exact ⟨-n, by rw [Int.mul_neg,Int.mul_comm]; omega⟩
    · exact ⟨n, by rw [Int.mul_comm]; omega⟩
  have ha := Int.natAbs_dvd_natAbs.mpr hd
  have := Nat.le_of_dvd (by decide : 0 < (1 : Int).natAbs) ha
  omega

def launch (P i : Nat) := prevPhase P (prevPhase P i)
def back (P i : Nat) := nextPhase P (nextPhase P i)
def echo (P i : Nat) := nextPhase P (back P i)
def side (P i : Nat) := nextPhase P (echo P i)

private theorem right_north (b : Bool) : (north b).right = east b := by cases b <;> rfl
private theorem right_east (b : Bool) : (east b).right = south b := by cases b <;> rfl
private theorem right_south (b : Bool) : (south b).right = west b := by cases b <;> rfl
private theorem right_west (b : Bool) : (west b).right = north b := by cases b <;> rfl

namespace Single
variable (s : Single P r b i)

include s

theorem face : inDir r i = east b ∧ outDir r i = south b := by
  have hi := s.level
  cases b
  · simp [row] at hi
    obtain ⟨_,_,h₁,h₂,_⟩ := botLayer_phase_rigid_of_layer_zero s.word s.zero s.phase hi
    exact ⟨h₁,h₂⟩
  · simp [row] at hi
    obtain ⟨_,_,h₁,h₂,_⟩ := topLayer_phase_rigid_of_layer_zero s.word s.zero s.phase hi
    exact ⟨h₁,h₂⟩

theorem enter : outDir r (prevPhase P i) = east b :=
  (outDir_prevPhase s.word.1 s.phase).trans s.face.1

theorem leave : inDir r (nextPhase P i) = south b :=
  (inDir_nextPhase s.word.1 s.phase).trans s.face.2

theorem separate :
    ¬Drift.SameClass (wordDrift P r) (wordPos r (nextPhase P i)) (wordPos r (prevPhase P i)) := by
  have ha := next_cell (prevPhase_lt s.phase) (nextPhase_prevPhase s.phase) s.enter
    (Drift.SameClass.refl _ _)
  have hb := next_cell s.phase rfl s.face.2 ha
  intro hc
  exact adjacent s.lanes (by cases b <;> simp [move,east,south] <;> omega) (hb.symm.trans hc)

theorem prev_level : layer (wordPos r (prevPhase P i)) = row P r b 1 := by
  have ha := layer_wordPos_prevPhase_of_layer_zero s.word.1 s.zero s.phase
  rw [s.level,s.face.1] at ha
  cases b <;> simp [row,east,layerDelta] at ha ⊢ <;> omega

theorem next_level : layer (wordPos r (nextPhase P i)) = row P r b 1 := by
  rw [layer_wordPos_nextPhase_of_layer_zero s.zero s.phase,s.level,s.face.2]
  cases b <;> simp [row,south,layerDelta] <;> omega

theorem one_even : row P r b 1 % 2 = 0 := by
  have := topLayer_odd_of_layer_zero s.word s.zero
  have := botLayer_odd_of_layer_zero s.word s.zero
  cases b <;> simp [row] <;> omega

theorem one_axis {j : Nat} (he : layer (wordPos r j) = row P r b 1) :
    inDir r j = north b ∨ inDir r j = south b := by
  have hh : (inDir r j).horizontal ≠ true := by
    intro hf; have := (inDir_horizontal_iff _ _).mp hf; rw [he, s.one_even] at this; contradiction
  cases b <;> cases hd : inDir r j <;>
    simp [Direction.horizontal,north,south,hd] at hh ⊢

theorem arrive {j : Nat} (hj : j < P) (he : layer (wordPos r j) = row P r b 1)
    (hd : inDir r j = south b) : j = nextPhase P i := by
  have ha := layer_wordPos_prevPhase_of_layer_zero s.word.1 s.zero hj
  rw [he,hd] at ha
  have hprev := s.only _ (prevPhase_lt hj) (by
    cases b <;> simp [row,south,layerDelta] at ha ⊢ <;> omega)
  rw [← hprev, nextPhase_prevPhase hj]

theorem depart {j : Nat} (hj : j < P) (he : layer (wordPos r j) = row P r b 1)
    (hd : outDir r j = east b) : j = prevPhase P i := by
  have ha := layer_wordPos_nextPhase_of_layer_zero s.zero hj
  rw [he,hd] at ha
  have hnext := s.only (nextPhase P j) (nextPhase_lt s.word.period_pos) (by
    cases b <;> simp [row,east,layerDelta] at ha ⊢ <;> omega)
  rw [← hnext, prevPhase_nextPhase hj]

theorem before : inDir r (prevPhase P i) = north b := by
  rcases s.one_axis s.prev_level with h|h
  · exact h
  · have he := s.arrive (prevPhase_lt s.phase) s.prev_level h
    exact False.elim (s.separate (by rw [he]; exact Drift.SameClass.refl _ _))

theorem after : outDir r (nextPhase P i) = west b := by
  have hn : outDir r (nextPhase P i) ≠ east b := by
    intro h
    have he := s.depart (nextPhase_lt s.word.period_pos) s.next_level h
    exact s.separate (by rw [he]; exact Drift.SameClass.refl _ _)
  unfold outDir at hn ⊢
  rw [s.leave] at hn ⊢
  cases b <;> cases hc : r (nextPhase P i) <;>
    simp [hc,turn,Direction.right,Direction.left,east,south,west] at hn ⊢

/-- The only possible white reads immediately below an isolated extreme
    are the visits before and after it, in two different lanes. -/
theorem white {j : Nat} (hj : j < P) (he : layer (wordPos r j) = row P r b 1)
    (hc : r j = false) : j = prevPhase P i ∨ j = nextPhase P i := by
  rcases s.one_axis he with hn | hs
  · left; apply s.depart hj he
    unfold outDir
    rw [hn,hc]
    cases b <;> rfl
  · exact Or.inr (s.arrive hj he hs)

theorem exit_zero : Drift.stableRank P r (nextPhase P i) = 0 := by
  let j := nextPhase P i
  have hj : j < P := nextPhase_lt s.word.period_pos
  have hc : j ∈ Drift.classPhases (wordDrift P r) P r (wordPos r j) :=
    Drift.mem_classPhases.mpr ⟨hj,Drift.SameClass.refl _ _⟩
  obtain ⟨k,hk,hz⟩ := Drift.stableRank_surjective_on_class rfl s.word.2.1
    (Nat.lt_of_le_of_lt (Nat.zero_le _) (Drift.stableRank_lt_class_length rfl s.word.2.1 hc))
  obtain ⟨hkP,hkc⟩ := Drift.mem_classPhases.mp hk
  have hkw : r k = false := by rw [Drift.consistentWord_stableRank_color s.word hkP,hz]; rfl
  have hke := (layer_eq_of_sameClass s.zero hkc).trans s.next_level
  rcases s.white hkP hke hkw with h|h
  · rw [h] at hkc
    exact False.elim (s.separate hkc.symm)
  · rwa [h] at hz

theorem launch_lt : launch P i < P := prevPhase_lt (prevPhase_lt s.phase)
theorem back_lt : back P i < P := nextPhase_lt s.word.period_pos
theorem echo_lt : echo P i < P := nextPhase_lt s.word.period_pos
theorem side_lt : side P i < P := nextPhase_lt s.word.period_pos

theorem launch_out : outDir r (launch P i) = north b :=
  (outDir_prevPhase s.word.1 (prevPhase_lt s.phase)).trans s.before

theorem launch_level : layer (wordPos r (launch P i)) = row P r b 2 := by
  have he := layer_wordPos_prevPhase_of_layer_zero s.word.1 s.zero (prevPhase_lt s.phase)
  rw [s.prev_level,s.before] at he
  unfold launch
  cases b <;> simp [row,north,layerDelta] at he ⊢ <;> omega

/-- The launch cannot arrive from the far side of the square: that
    would revisit the rank-zero exit four steps after a prior visit. -/
theorem launch_in : inDir r (launch P i) = east b := by
  have hn : inDir r (launch P i) ≠ west b := by
    intro hw
    have hk := (outDir_prevPhase s.word.1 s.launch_lt).trans hw
    have hret := square_rank s.word (prevPhase_lt s.launch_lt)
      (nextPhase_prevPhase s.launch_lt) (nextPhase_prevPhase (prevPhase_lt s.phase))
      (nextPhase_prevPhase s.phase) rfl (west b) hk
      (by rw [right_west]; exact s.launch_out)
      (by rw [right_west,right_north]; exact s.enter)
      (by rw [right_west,right_north,right_east]; exact s.face.2)
    rw [s.exit_zero] at hret
    omega
  have hh := s.launch_out
  unfold outDir at hh
  cases b <;> cases hd : inDir r (launch P i) <;> cases hc : r (launch P i) <;>
    simp [hd,hc,north,east,west,turn,Direction.left,Direction.right] at hh hn ⊢

theorem launch_black : r (launch P i) = true := by
  have hh := s.launch_out
  unfold outDir at hh
  rw [s.launch_in] at hh
  cases b <;> cases hc : r (launch P i) <;>
    simp [hc,north,east,turn,Direction.left,Direction.right] at hh ⊢

theorem back_rank : Drift.stableRank P r (back P i) = Drift.stableRank P r (launch P i) + 1 :=
  square_rank s.word s.launch_lt (nextPhase_prevPhase (prevPhase_lt s.phase))
    (nextPhase_prevPhase s.phase) rfl rfl (north b) s.launch_out
    (by rw [right_north]; exact s.enter)
    (by rw [right_north,right_east]; exact s.face.2)
    (by rw [right_north,right_east,right_south]; exact s.after)

theorem back_same :
    Drift.SameClass (wordDrift P r) (wordPos r (back P i)) (wordPos r (launch P i)) := by
  have h₁ := next_cell s.launch_lt (nextPhase_prevPhase (prevPhase_lt s.phase)) s.launch_out
    (Drift.SameClass.refl _ _)
  have h₂ := next_cell (prevPhase_lt s.phase) (nextPhase_prevPhase s.phase) s.enter h₁
  have h₃ := next_cell s.phase rfl s.face.2 h₂
  have h₄ := next_cell (nextPhase_lt s.word.period_pos) rfl s.after h₃
  have he : move (move (move (move (wordPos r (launch P i)) (north b)) (east b))
      (south b)) (west b) = wordPos r (launch P i) := by
    cases b <;> apply Prod.ext <;> simp [north,east,south,west,move] <;> omega
  rw [he] at h₄
  exact h₄

theorem back_level : layer (wordPos r (back P i)) = row P r b 2 :=
  (layer_eq_of_sameClass s.zero s.back_same).trans s.launch_level

theorem back_white : r (back P i) = false := by
  have hc := s.launch_black
  rw [Drift.consistentWord_stableRank_color s.word s.launch_lt,decide_eq_true_eq] at hc
  rw [Drift.consistentWord_stableRank_color s.word s.back_lt,s.back_rank,decide_eq_false_iff_not]
  omega

theorem back_out : outDir r (back P i) = north b := by
  have hd : inDir r (back P i) = west b :=
    (inDir_nextPhase s.word.1 (nextPhase_lt s.word.period_pos)).trans s.after
  unfold outDir
  rw [s.back_white,hd]
  cases b <;> rfl

theorem echo_rank : Drift.stableRank P r (echo P i) = Drift.stableRank P r (prevPhase P i) + 1 :=
  square_rank s.word (prevPhase_lt s.phase) (nextPhase_prevPhase s.phase)
    rfl rfl rfl (east b) s.enter
    (by rw [right_east]; exact s.face.2)
    (by rw [right_east,right_south]; exact s.after)
    (by rw [right_east,right_south,right_west]; exact s.back_out)

theorem echo_level : layer (wordPos r (echo P i)) = row P r b 1 := by
  unfold echo
  rw [layer_wordPos_nextPhase_of_layer_zero s.zero s.back_lt,s.back_level,s.back_out]
  cases b <;> simp [row,north,layerDelta] <;> omega

theorem echo_out : outDir r (echo P i) = west b := by
  have hd : inDir r (echo P i) = north b :=
    (inDir_nextPhase s.word.1 s.back_lt).trans s.back_out
  have hn : outDir r (echo P i) ≠ east b := by
    intro he
    have eq := s.depart s.echo_lt s.echo_level he
    have hr := s.echo_rank
    rw [eq] at hr
    omega
  unfold outDir at hn ⊢
  rw [hd] at hn ⊢
  cases b <;> cases hc : r (echo P i) <;>
    simp [hc,turn,Direction.right,Direction.left,east,north,west] at hn ⊢

theorem side_level : layer (wordPos r (side P i)) = row P r b 2 := by
  unfold side
  rw [layer_wordPos_nextPhase_of_layer_zero s.zero s.echo_lt,s.echo_level,s.echo_out]
  cases b <;> simp [row,west,layerDelta] <;> omega

theorem side_separate :
    ¬Drift.SameClass (wordDrift P r) (wordPos r (side P i)) (wordPos r (launch P i)) := by
  have ha := next_cell s.back_lt rfl s.back_out s.back_same
  have hb := next_cell s.echo_lt rfl s.echo_out ha
  intro hc
  exact adjacent s.lanes (by cases b <;> simp [move,north,west] <;> omega) (hb.symm.trans hc)

/-- A singleton wall and the next odd row have at least six phases
    between them. Three phases live in the launch class, and both a
    return transit and a side visit must be accounted for. -/
theorem five (hw : 4 ≤ layerWidth P r) :
    5 ≤ (layerPhases P r (row P r b 2)).length := by
  have hl : botLayer P r < row P r b 2 := by
    unfold layerWidth at hw; cases b <;> simp [row] <;> omega
  have hu : row P r b 2 < topLayer P r := by
    unfold layerWidth at hw; cases b <;> simp [row] <;> omega
  have ht : row P r b 2 % 2 = 1 := by
    have := topLayer_odd_of_layer_zero s.word s.zero
    have := botLayer_odd_of_layer_zero s.word s.zero
    cases b <;> simp [row] <;> omega
  have hm := mem_layerPhases.mpr ⟨s.launch_lt,s.launch_level⟩
  have hb := mem_layerPhases.mpr ⟨s.back_lt,s.back_level⟩
  obtain ⟨u,hu',cu,pu⟩ := white_predecessor s.word s.zero hm s.launch_black
  obtain ⟨j,hj,aj,bj⟩ := through s.word s.zero hl hu (!b)
  have cj := black_of_through hj ht aj bj
  have diff : j ≠ launch P i := by
    rintro rfl
    unfold beta at bj
    rw [s.launch_out] at bj
    cases b <;> contradiction
  have other : ∃ t ∈ layerPhases P r (row P r b 2), t ≠ j ∧
      ¬Drift.SameClass (wordDrift P r) (wordPos r t) (wordPos r (launch P i)) := by
    by_cases hx : Drift.SameClass (wordDrift P r) (wordPos r j) (wordPos r (launch P i))
    · exact ⟨side P i,mem_layerPhases.mpr ⟨s.side_lt,s.side_level⟩,
        fun he => s.side_separate (he.symm ▸ hx),s.side_separate⟩
    · obtain ⟨v,hv,cv,pv⟩ := white_predecessor s.word s.zero hj cj
      exact ⟨v,hv,fun he => by rw [he,cj] at cv; contradiction,fun hc => hx (pv.1.symm.trans hc)⟩
  obtain ⟨t,hmt,htj,htc⟩ := other
  have htl : t ≠ launch P i := by intro he; rw [he] at htc; exact htc (Drift.SameClass.refl _ _)
  have htb : t ≠ back P i := by intro he; rw [he] at htc; exact htc s.back_same
  have htu : t ≠ u := by intro he; rw [he] at htc; exact htc pu.1
  have hub : u ≠ back P i := by
    intro he
    have h₁ := pu.2
    rw [he,s.back_rank] at h₁
    omega
  have cl := s.launch_black
  have cb := s.back_white
  have hn : [launch P i,back P i,u,j,t].Nodup := by simp; grind
  have hs : [launch P i,back P i,u,j,t] ⊆ layerPhases P r (row P r b 2) := by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl <;> assumption
  exact hn.length_le_of_subset hs

end Single

theorem six (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1.natAbs) (hw : 4 ≤ layerWidth P r) (b : Bool) :
    6 ≤ (layerPhases P r (row P r b 0)).length + (layerPhases P r (row P r b 2)).length := by
  obtain ⟨i,hi,he⟩ : ∃ i < P, layer (wordPos r i) = row P r b 0 := by
    cases b
    · simpa [row] using exists_botLayer_phase (w:=r) h.period_pos
    · simpa [row] using exists_topLayer_phase (w:=r) h.period_pos
  have hi' := mem_layerPhases.mpr ⟨hi,he⟩
  by_cases hs : ∀ j, j < P → layer (wordPos r j) = row P r b 0 → j = i
  · have s : Single P r b i := ⟨h,hz,hk,hi,he,hs⟩
    have := s.five hw
    have := List.length_pos_of_mem hi'
    omega
  · obtain ⟨j,hj,ej,ne⟩ : ∃ j, j < P ∧ layer (wordPos r j) = row P r b 0 ∧ j ≠ i := by
      apply Classical.byContradiction
      intro no
      exact hs fun j hj ej => Classical.byContradiction fun ne => no ⟨j,hj,ej,ne⟩
    have hn : [j,i].Nodup := by simp [ne]
    have hq : 2 ≤ (layerPhases P r (row P r b 0)).length :=
      hn.length_le_of_subset (by
        intro a ha; simp at ha
        rcases ha with rfl|rfl
        · exact mem_layerPhases.mpr ⟨hj,ej⟩
        · exact hi')
    have hl : botLayer P r < row P r b 2 := by
      unfold layerWidth at hw; cases b <;> simp [row] <;> omega
    have hu : row P r b 2 < topLayer P r := by
      unfold layerWidth at hw; cases b <;> simp [row] <;> omega
    have ht : row P r b 2 % 2 = 1 := by
      have := topLayer_odd_of_layer_zero h hz
      have := botLayer_odd_of_layer_zero h hz
      cases b <;> simp [row] <;> omega
    have := four h hz hl hu ht
    omega

end LangtonsAnt.OddTransit.Wall
