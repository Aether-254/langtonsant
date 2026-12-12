import RecordThirty

/-!
At a four-column translating tail of period at most 104 there are
at most 24 west steps in one period. A fixed column can see at most
one of two corresponding steps spaced a period apart. We may therefore
start at a record crossing with at most five west exits in two periods,
or else all four residues have six and we choose the fastest rotation
of the four record waiting times.
-/

namespace LangtonsAnt.AxialScan

def tally (f : State → Nat) (s : State) : Nat → Nat
  | 0 => 0
  | n+1 => tally f s n + f (run s n)

theorem tally_add (f : State → Nat) (s : State) (m n : Nat) :
    tally f s (m+n) = tally f s m + tally f (run s m) n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [Nat.add_succ, tally, tally, ih, run_add, Nat.add_assoc]

def west (s : State) : Nat := if (step s).dir = .west then 1 else 0

def line (x : Int) (s : State) : Nat := if s.pos.1 = x then west s else 0

def residue (x : Int) (s : State) : Nat := if (s.pos.1-x)%4 = 0 then west s else 0

theorem tick_west (s : State) :
    RecordFront.tick (step s) + 4*(west s : Int) = RecordFront.tick s + 1 := by
  obtain ⟨b,p,d⟩ := s
  cases d <;> cases h : b p <;>
    simp [step, RecordFront.tick, west, h, turn, Direction.left, Direction.right,
      Direction.horizontal, move] <;> omega

theorem tick_tally (s : State) (n : Nat) :
    RecordFront.tick (run s n) + 4*(tally west s n : Int) =
      RecordFront.tick s + (n:Int) := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [run_succ, tally]
    have := tick_west (run s n)
    omega

theorem tally_mod_four (s : State) (L : Int) (n : Nat) :
    tally (residue L) s n + tally (residue (L+1)) s n +
      tally (residue (L+2)) s n + tally (residue (L+3)) s n =
        tally west s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : ∀ a : State, residue L a + residue (L+1) a +
        residue (L+2) a + residue (L+3) a = west a := by
      intro a
      unfold residue
      split <;> split <;> split <;> split <;> omega
    simp only [tally]
    have := h (run s n)
    omega

theorem tally_translate (s : State) (v : Point) (n : Nat) :
    tally (line 0) (translate v s) n = tally (line (-v.1)) s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally, tally, ih, translate_run]
    have hw (s : State) : west (translate v s) = west s := by
      unfold west
      rw [translate_step]
      rfl
    have he : (translate v (run s n)).pos.1 = 0 ↔ (run s n).pos.1 = -v.1 := by
      simp only [translate, addPoint]; omega
    simp only [line, hw, he]

variable {s : State} {T P : Nat}

theorem west_period (h : HighwayFrom s T P (4,0)) {t : Nat} (ht : T ≤ t) :
    west (run s (t+P)) = west (run s t) := by
  unfold west
  have hh := (h (t+1) (by omega)).2
  rw [show t+1+P = t+P+1 by omega, run_succ, run_succ] at hh
  rw [hh]

theorem residue_period (h : HighwayFrom s T P (4,0)) (L : Int)
    {t : Nat} (ht : T ≤ t) : residue L (run s (t+P)) = residue L (run s t) := by
  unfold residue
  rw [(h t ht).1, west_period h ht]
  dsimp only
  split <;> split <;> first | rfl | omega

theorem tally_period (h : HighwayFrom s T P (4,0)) (L : Int)
    {t : Nat} (ht : T ≤ t) : tally (residue L) (run s t) P =
      tally (residue L) (run s T) P := by
  induction ht with
  | refl => rfl
  | @step t ht ih =>
    have h1 := tally_add (residue L) (run s t) 1 P
    rw [Nat.add_comm 1 P, tally, tally, tally, ← run_add, ← run_add,
        residue_period h L ht, ← run_add, Nat.add_zero, Nat.zero_add, Nat.add_comm] at h1
    exact (Nat.add_left_cancel h1).symm.trans ih

theorem tally_line (h : HighwayFrom s T P (4,0)) (L : Int)
    {t : Nat} (ht : T ≤ t) : tally (line L) (run s t) (P+P) ≤
      tally (residue L) (run s T) P := by
  rw [tally_add, ← tally_period h L ht]
  suffices ∀ n, tally (line L) (run s t) n +
      tally (line L) (run (run s t) P) n ≤ tally (residue L) (run s t) n from this P
  intro n
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have hx : line L (run (run s t) n) + line L (run (run (run s t) P) n) ≤
        residue L (run (run s t) n) := by
      rw [← run_add, ← run_add, ← run_add, show t+(P+n) = t+n+P by omega]
      unfold line residue
      rw [(h (t+n) (by omega)).1, west_period h (by omega)]
      dsimp only
      split <;> split <;> split <;> omega
    simp only [tally]
    omega

/-- All finite-support boards have a white eastern half-plane. -/
theorem white (hf : FiniteSupport s.board) :
    ∃ L : Int, s.pos.1 < L ∧ ∀ p : Point, L ≤ p.1 → s.board p = false := by
  obtain ⟨l, hl⟩ := hf
  have hh : ∃ k : Int, ∀ p ∈ l, p.1 ≤ k := by
    clear hl
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons q qs ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨max k q.1, ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hm
      · omega
      · have := hk p hm; omega
  obtain ⟨k, hk⟩ := hh
  refine ⟨max s.pos.1 k + 1, by omega, ?_⟩
  intro p hp
  cases hbp : s.board p with
  | false => rfl
  | true => have := hk p (hl p hbp); omega

theorem x_le (s : State) (n : Nat) : (run s n).pos.1 ≤ s.pos.1 + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (run s (n+1)).pos = move (run s n).pos (run s (n+1)).dir := rfl
    rw [h]
    cases (run s (n+1)).dir <;> simp only [move] <;> omega

structure First (s : State) (L : Int) (t : Nat) : Prop where
  x : (run s t).pos.1 = L
  dir : (run s t).dir = .east
  pre : ∀ i, i < t → (run s i).pos.1 < L

theorem First.unique {L : Int} {t u : Nat} (a : First s L t) (b : First s L u) : t = u := by
  have ha := a.x
  have hb := b.x
  by_cases ht : t < u
  · have := b.pre t ht; omega
  by_cases hu : u < t
  · have := a.pre u hu; omega
  omega

theorem first_hit (h : HighwayFrom s T P (4,0)) {L : Int} (hL : s.pos.1 < L) :
    ∃ t : Nat, First s L t := by
  have hsoon (n : Nat) : (run s (T + n*P)).pos.1 = (run s T).pos.1 + 4*(n:Int) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, (h _ (by omega)).1]
      dsimp only
      omega
  let j := (L - (run s T).pos.1).toNat
  have hj : L ≤ (run s (T+j*P)).pos.1 := by rw [hsoon]; unfold j; omega
  obtain ⟨t, ht, hmin⟩ := exists_least (p := fun i => L ≤ (run s i).pos.1)
    (T+j*P+1) (T+j*P) (by omega) hj
  have hpre : ∀ i, i < t → (run s i).pos.1 < L :=
    fun i hi => Int.lt_of_not_ge (hmin i hi)
  cases t with
  | zero => rw [run_zero] at ht; omega
  | succ t =>
    have hl := hpre t (by omega)
    have hm : (run s (t+1)).pos = move (run s t).pos (run s (t+1)).dir := rfl
    have hd : (run s (t+1)).dir = .east := by
      rw [hm] at ht
      cases he : (run s (t+1)).dir <;> rw [he] at ht <;> simp only [move] at ht <;>
        first | rfl | omega
    refine ⟨t+1, ?_, hd, hpre⟩
    rw [hm, hd]
    rw [hm, hd] at ht
    simp only [move] at ht ⊢
    omega

theorem First.shift {L : Int} {t : Nat} (a : First s L t)
    (h : HighwayFrom s T P (4,0)) (hL : s.pos.1 + (T:Int) + P < L) :
    First s (L+4) (t+P) := by
  have hx := a.x
  have hu := x_le s t
  have ht : T ≤ t := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [(h t ht).1, hx]
  · rw [(h t ht).2, a.dir]
  · intro i hi
    by_cases hb : i < T+P
    · have := x_le s i; omega
    have hpre := a.pre (i-P) (by omega)
    rw [show i = i-P+P by omega, (h (i-P) (by omega)).1]
    dsimp only
    omega


theorem early_rotation (τ : Nat → Nat) (h : ∀ i, τ (i+4) = τ i + P)
    (hp : P ≤ 104) :
    ∃ i : Nat, i ≤ 3 ∧ ∀ j, 0 < j → j ≤ 3 → τ (i+j) ≤ τ i + 26*j := by
  have h4 : τ 4 = τ 0 + P := h 0
  have h5 : τ 5 = τ 1 + P := h 1
  have h6 : τ 6 = τ 2 + P := h 2
  have hm :
      (τ 1 ≤ τ 0 + 26 ∧ τ 2 ≤ τ 0 + 52 ∧ τ 3 ≤ τ 0 + 78) ∨
      (τ 2 ≤ τ 1 + 26 ∧ τ 3 ≤ τ 1 + 52 ∧ τ 4 ≤ τ 1 + 78) ∨
      (τ 3 ≤ τ 2 + 26 ∧ τ 4 ≤ τ 2 + 52 ∧ τ 5 ≤ τ 2 + 78) ∨
      (τ 4 ≤ τ 3 + 26 ∧ τ 5 ≤ τ 3 + 52 ∧ τ 6 ≤ τ 3 + 78) := by omega
  rcases hm with hh | hh | hh | hh
  · refine ⟨0, by decide, ?_⟩
    intro j hj h3
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl <;>
      first | exact hh.1 | exact hh.2.1 | exact hh.2.2
  · refine ⟨1, by decide, ?_⟩
    intro j hj h3
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl <;>
      first | exact hh.1 | exact hh.2.1 | exact hh.2.2
  · refine ⟨2, by decide, ?_⟩
    intro j hj h3
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl <;>
      first | exact hh.1 | exact hh.2.1 | exact hh.2.2
  · refine ⟨3, by decide, ?_⟩
    intro j hj h3
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl <;>
      first | exact hh.1 | exact hh.2.1 | exact hh.2.2

theorem choose_launch (τ : Nat → Nat) (L : Int) (h : HighwayFrom s T P (4,0))
    (hp : P ≤ 104) (hτ : ∀ i, τ (i+4) = τ i + P) :
    ∃ i k m : Nat, ((k = 5 ∧ m = 3) ∨ (k = 6 ∧ m = 0)) ∧
      tally (residue (L+i)) (run s T) P ≤ k ∧
      ∀ j, m < j → j ≤ 3 → τ (i+j) ≤ τ i + 26*j := by
  have hd := tick_tally (run s T) P
  rw [← run_add] at hd
  unfold RecordFront.tick at hd
  rw [(h T (by omega)).1, (h T (by omega)).2] at hd
  dsimp only at hd
  have hu : tally west (run s T) P ≤ 24 := by omega
  have hs := tally_mod_four (run s T) L P
  by_cases he : ∃ i : Nat, i ≤ 3 ∧ tally (residue (L+i)) (run s T) P ≤ 5
  · obtain ⟨i, _, hi⟩ := he
    exact ⟨i, 5, 3, .inl ⟨rfl,rfl⟩, hi, by intro j hj hj'; omega⟩
  have hm : ∀ i : Nat, i ≤ 3 → 6 ≤ tally (residue (L+i)) (run s T) P :=
    fun i hi => Nat.le_of_not_gt (fun hn => he ⟨i, hi, by omega⟩)
  have h0 : 6 ≤ tally (residue L) (run s T) P := by simpa using hm 0 (by decide)
  have h1 : 6 ≤ tally (residue (L+1)) (run s T) P := hm 1 (by decide)
  have h2 : 6 ≤ tally (residue (L+2)) (run s T) P := hm 2 (by decide)
  have h3 : 6 ≤ tally (residue (L+3)) (run s T) P := hm 3 (by decide)
  obtain ⟨i, hi, hi'⟩ := early_rotation τ hτ hp
  refine ⟨i, 6, 0, .inr ⟨rfl,rfl⟩, ?_, hi'⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  · simp; omega
  · exact (show tally (residue (L+1)) (run s T) P ≤ 6 by omega)
  · exact (show tally (residue (L+2)) (run s T) P ≤ 6 by omega)
  · exact (show tally (residue (L+3)) (run s T) P ≤ 6 by omega)

def qrun (s : State) (n : Nat) : State := run s (2*n)

theorem qadd (s : State) (m n : Nat) : qrun s (m+n) = qrun (qrun s m) n := by
  unfold qrun
  rw [Nat.mul_add, run_add]

structure Start (s : State) (k m n : Nat) : Prop where
  pos : s.pos = (0,0)
  dir : s.dir = .east
  white : ∀ p : Point, 0 ≤ p.1 → s.board p = false
  time : n ≤ 52
  first : (qrun s n).pos = (4,0)
  before : ∀ i, i < n → (qrun s i).pos.1 < 4
  second : (qrun s (n+n)).pos = (8,0)
  prior : ∀ i, i < n+n → (qrun s i).pos.1 < 8
  west : tally (line 0) s (2*(n+n)) ≤ k
  early : ∀ j, m < j → j ≤ 3 → ∃ i, i ≤ n ∧ i ≤ 13*j ∧ (j:Int) ≤ (qrun s i).pos.1

theorem launch_of_period (hf : FiniteSupport s.board) (h : HighwayFrom s T P (4,0))
    (hp : P ≤ 104) :
    ∃ a k m n, ((k = 5 ∧ m = 3) ∨ (k = 6 ∧ m = 0)) ∧ Start a k m n := by
  obtain ⟨B, hb, hw⟩ := white hf
  let L := B + T + P
  have hL : s.pos.1 + (T:Int) + P < L := by unfold L; omega
  have hs (j : Nat) := first_hit h (L := L+j) (by omega)
  let τ (j : Nat) := Classical.choose (hs j)
  have hτ (j : Nat) : First s (L+j) (τ j) := Classical.choose_spec (hs j)
  have hper (j : Nat) : τ (j+4) = τ j + P := by
    apply (hτ (j+4)).unique
    rw [show L+((j+4:Nat):Int) = L+j+4 by omega]
    exact (hτ j).shift h (by omega)
  obtain ⟨j,k,m,hm,hc,he⟩ := choose_launch τ L h hp hper
  let t := τ j
  let a := run s t
  have ha : First s (L+j) t := hτ j
  have hx : a.pos.1 = L+j := ha.x
  have ht : T ≤ t := by
    have := x_le s t
    have := ha.x
    omega
  have h1 := ha.shift h (by omega)
  have h2 := h1.shift h (by omega)
  have h4 := (h t ht).1
  have h8 := (h (t+P) (by omega)).1
  rw [h4] at h8
  have hcl := h.x_clock
  dsimp only at hcl
  let n := P/2
  have hn : 2*n = P := by unfold n; omega
  have hr (i : Nat) : (qrun (translate (negPoint a.pos) a) i).pos =
      ((run s (t+2*i)).pos.1 - a.pos.1, (run s (t+2*i)).pos.2 - a.pos.2) := by
    rw [qrun, translate_run, run_add]
    simp only [translate, addPoint, negPoint, a]
    apply Prod.ext <;> simp only <;> omega
  refine ⟨translate (negPoint a.pos) a, k, m, n, hm, ?_⟩
  constructor
  · simp only [translate, negPoint, addPoint]
    apply Prod.ext <;> simp <;> omega
  · exact ha.dir
  · intro p hp'
    have hu : ∀ i, i < t → (run s i).pos ≠ subPoint p (negPoint a.pos) := by
      intro i hi hq
      have := ha.pre i hi
      rw [hq] at this
      simp only [subPoint, negPoint] at this
      omega
    change (run s t).board (subPoint p (negPoint a.pos)) = false
    rw [RecordFront.no_visit _ _ _ hu]
    apply hw
    simp only [subPoint, negPoint]
    unfold L at hx
    omega
  · omega
  · rw [hr, hn, h4]
    unfold a
    apply Prod.ext <;> simp <;> omega
  · intro i hi
    rw [hr]
    have := h1.pre (t+2*i) (by omega)
    dsimp only
    omega
  · rw [hr, show t + 2*(n+n) = t+P+P by omega, h8]
    unfold a
    apply Prod.ext <;> simp <;> omega
  · intro i hi
    rw [hr]
    have := h2.pre (t+2*i) (by omega)
    dsimp only
    omega
  · rw [show 2*(n+n) = P+P by omega, tally_translate]
    simp only [negPoint, Int.neg_neg, hx]
    exact Nat.le_trans (tally_line h (L+j) ht) hc
  · intro d hd h3
    have hh := hτ (j+d)
    have hdt : t ≤ τ (j+d) := by
      apply Nat.le_of_not_gt
      intro hdt
      have := ha.pre _ hdt
      rw [hh.x] at this
      omega
    have hdp : τ (j+d) ≤ t+P := by
      apply Nat.le_of_not_gt
      intro hdp
      have := hh.pre _ hdp
      rw [h1.x] at this
      omega
    have hc1 := RecordFront.tick_run s t
    have hc2 := RecordFront.tick_run s (τ (j+d))
    unfold RecordFront.tick at hc1 hc2
    rw [ha.dir] at hc1
    rw [hh.dir] at hc2
    simp only [Direction.horizontal, ↓reduceIte] at hc1 hc2
    have hde : τ (j+d) ≤ t + 26*d := he d hd h3
    let i := (τ (j+d) - t)/2
    have hi : t+2*i = τ (j+d) := by unfold i; omega
    refine ⟨i, by omega, by omega, ?_⟩
    rw [hr, hi]
    dsimp only
    rw [hh.x, hx]
    omega

end LangtonsAnt.AxialScan

