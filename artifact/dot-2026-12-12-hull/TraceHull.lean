import Symmetry

/-!
# Endpoint boards retain the geometric extent of a finite trace

Every northeast-maximal visited site is an endpoint or changed its
color. Indeed, away from the endpoints all its visits are forced to
have the same corner color, so it is visited just once. Rotate this
statement to recover every supporting half-plane of the trace from the
two endpoint positions and the symmetric difference of their boards.
No finite support is needed.
-/
namespace LangtonsAnt.TraceHull

def Mark (s t : State) (p : Point) : Prop :=
  p = s.pos ∨ p = t.pos ∨ s.board p ≠ t.board p

/-- No change is possible at a site not read in [0,N). -/
theorem untouched (s : State) (N : Nat) (p : Point)
    (h : ∀ i < N, (run s i).pos ≠ p) : (run s N).board p = s.board p := by
  induction N with
  | zero => rfl
  | succ n ih =>
    change flip (run s n).board (run s n).pos p = _
    rw [flip_other _ (Ne.symm (h n (by omega)))]
    exact ih (fun i hi => h i (by omega))

/-- A site whose visits all have the same read color is either unread
or read exactly once. -/
theorem fixed_read (s : State) (N : Nat) (p : Point) (c : Bool)
    (h : ∀ i < N, (run s i).pos = p → (run s i).board p = c) :
    (∀ i < N, (run s i).pos ≠ p) ∨
    (s.board p = c ∧ (run s N).board p = !c ∧
      ∃ i < N, (run s i).pos = p ∧ ∀ j < N, (run s j).pos = p → i = j) := by
  induction N with
  | zero => exact Or.inl (by simp)
  | succ n ih =>
    have hh := ih (fun i hi => h i (by omega))
    by_cases hp : (run s n).pos = p
    · have hc := h n (by omega) hp
      rcases hh with h₀ | ⟨_,he,_⟩
      · right
        have hs := untouched s n p h₀
        refine ⟨hs.symm.trans hc,?_,n,by omega,hp,?_⟩
        · change flip (run s n).board (run s n).pos p = _
          rw [hp,flip_same,hc]
        · intro j hj he
          by_cases ht : j < n
          · exact (h₀ j ht he).elim
          · omega
      · rw [hc] at he
        cases c <;> contradiction
    · rcases hh with h₀ | ⟨hs,he,i,hi,hm,hu⟩
      · left
        intro j hj
        by_cases ht : j = n
        · rwa [ht]
        · exact h₀ j (by omega)
      · right
        refine ⟨hs,?_,i,by omega,hm,?_⟩
        · change flip (run s n).board (run s n).pos p = _
          rw [flip_other _ (Ne.symm hp),he]
        · intro j hj hjp
          have : j ≠ n := by intro h';subst j;exact hp hjp
          exact hu j (by omega) hjp

def Peak (s : State) (N : Nat) (p : Point) : Prop :=
  ∀ j ≤ N, p.1 ≤ (run s j).pos.1 → p.2 ≤ (run s j).pos.2 →
    weight (run s j).pos ≤ weight p

private theorem neighbor_bound {s : State} {N : Nat} {p : Point}
    (h : Peak s N p) {j : Nat} (hj : j ≤ N) {d : Direction}
    (he : move p d = (run s j).pos ∨ move (run s j).pos d = p) :
    weight (run s j).pos ≤ weight p := by
  by_cases hw : weight (run s j).pos ≤ weight p
  · exact hw
  apply h j hj <;>
    rcases he with he | he <;>
    have hx := congrArg Prod.fst he <;> have hy := congrArg Prod.snd he <;>
    cases d <;> simp only [weight,move] at hx hy hw <;> omega

/-- The first and last positions must be retained: those visits can
lack one of the two neighbors in the observed trace. -/
theorem Peak.mark {s : State} {N i : Nat} (hi : i ≤ N)
    (h : Peak s N (run s i).pos) : Mark s (run s N) (run s i).pos := by
  let p := (run s i).pos
  by_cases hs : p = s.pos
  · exact Or.inl hs
  by_cases ht : p = (run s N).pos
  · exact Or.inr (Or.inl ht)
  have hv : i < N := by
    by_cases he : i = N
    · exact (ht (congrArg (fun k => (run s k).pos) he)).elim
    · omega
  let c := !(run s i).dir.horizontal
  have hc : ∀ j < N, (run s j).pos = p → (run s j).board p = c := by
    intro j hj hp
    cases j with
    | zero => exact (hs hp.symm).elim
    | succ j =>
      have hm : move (run s j).pos (run s (j+1)).dir = p := hp
      have hnext : move p (turn ((run s (j+1)).board p) (run s (j+1)).dir) =
          (run s (j+1+1)).pos := by rw [← hp];rfl
      have hl : weight (run s j).pos ≤ weight p :=
        neighbor_bound h (by omega) (Or.inr hm)
      have hu : weight (move p (turn ((run s (j+1)).board p) (run s (j+1)).dir)) ≤ weight p := by
        rw [hnext]
        exact neighbor_bound h (by omega) (Or.inl hnext)
      have he : (run s (j+1)).dir.horizontal = (run s i).dir.horizontal :=
        same_cell_same_axis s hp
      exact (corner_color hm hl hu).trans (congrArg Bool.not he)
  rcases fixed_read s N p c hc with h₀ | ⟨h₁,h₂,_⟩
  · exact (h₀ i hv rfl).elim
  · right;right
    change s.board p ≠ (run s N).board p
    rw [h₁,h₂]
    cases c <;> decide

/-- Every visited position is weakly dominated by a marked position
of the same trace. -/
theorem northeast (s : State) (N i : Nat) (hi : i ≤ N) :
    ∃ j ≤ N, (run s i).pos.1 ≤ (run s j).pos.1 ∧ (run s i).pos.2 ≤ (run s j).pos.2 ∧
      Mark s (run s N) (run s j).pos := by
  let p := (run s i).pos
  let xs := (List.range (N+1)).filter fun j =>
    decide (p.1 ≤ (run s j).pos.1 ∧ p.2 ≤ (run s j).pos.2)
  let f := fun j => weight (run s j).pos
  have mem (j : Nat) : j ∈ xs ↔ j ≤ N ∧ p.1 ≤ (run s j).pos.1 ∧ p.2 ≤ (run s j).pos.2 := by
    simp [xs,Nat.lt_succ_iff]
  have hne : xs.map f ≠ [] := List.ne_nil_of_mem
    (List.mem_map.mpr ⟨i,(mem i).mpr ⟨hi,Int.le_refl _,Int.le_refl _⟩,rfl⟩)
  obtain ⟨j,hj,hm⟩ := List.mem_map.mp (List.max_mem hne)
  obtain ⟨h₁,h₂,h₃⟩ := (mem j).mp hj
  refine ⟨j,h₁,h₂,h₃,Peak.mark h₁ ?_⟩
  intro k hk hx hy
  have hm' := List.le_max_of_mem (l:=xs.map f) (a:=f k)
    (List.mem_map.mpr ⟨k,(mem k).mpr ⟨hk,by omega,by omega⟩,rfl⟩)
  change f k ≤ f j
  rw [hm]
  exact hm'

theorem mark_rotate (r : Direction) (s t : State) (p : Point) :
    Mark (rotateState r s) (rotateState r t) (rotatePoint r p) ↔ Mark s t p := by
  have he (q : Point) : rotatePoint r p = rotatePoint r q ↔ p = q :=
    ⟨fun h => by simpa using congrArg (rotatePoint (inverseRotation r)) h,fun h => by rw [h]⟩
  simp [Mark,rotateState,he]

theorem orthant (s : State) (N i : Nat) (hi : i ≤ N) (r : Direction) :
    ∃ j ≤ N, (rotatePoint r (run s i).pos).1 ≤ (rotatePoint r (run s j).pos).1 ∧
      (rotatePoint r (run s i).pos).2 ≤ (rotatePoint r (run s j).pos).2 ∧
      Mark s (run s N) (run s j).pos := by
  obtain ⟨j,hj,hx,hy,hm⟩ := northeast (rotateState r s) N i hi
  rw [rotate_run,rotate_run] at hx hy
  rw [rotate_run,rotate_run] at hm
  exact ⟨j,hj,hx,hy,(mark_rotate _ _ _ _).mp hm⟩

def score (a b : Int) (p : Point) : Int := a*p.1 + b*p.2

private theorem nonpos_mul {a x y : Int} (ha : a ≤ 0) (h : y ≤ x) : a*x ≤ a*y := by
  have hi := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ -a by omega)
  rw [Int.neg_mul,Int.neg_mul] at hi
  omega

theorem linear_witness (s : State) (N i : Nat) (hi : i ≤ N) (a b : Int) :
    ∃ j ≤ N, score a b (run s i).pos ≤ score a b (run s j).pos ∧
      Mark s (run s N) (run s j).pos := by
  rcases Int.le_total 0 a with ha | ha <;> rcases Int.le_total 0 b with hb | hb
  · obtain ⟨j,hj,hx,hy,hm⟩ := orthant s N i hi .north
    exact ⟨j,hj,Int.add_le_add (Int.mul_le_mul_of_nonneg_left hx ha)
      (Int.mul_le_mul_of_nonneg_left hy hb),hm⟩
  · obtain ⟨j,hj,hy,hx,hm⟩ := orthant s N i hi .west
    simp only [rotatePoint] at hy hx
    exact ⟨j,hj,Int.add_le_add (Int.mul_le_mul_of_nonneg_left hx ha)
      (nonpos_mul hb (by omega)),hm⟩
  · obtain ⟨j,hj,hy,hx,hm⟩ := orthant s N i hi .east
    simp only [rotatePoint] at hy hx
    exact ⟨j,hj,Int.add_le_add (nonpos_mul ha (by omega))
      (Int.mul_le_mul_of_nonneg_left hy hb),hm⟩
  · obtain ⟨j,hj,hx,hy,hm⟩ := orthant s N i hi .south
    simp only [rotatePoint] at hy hx
    exact ⟨j,hj,Int.add_le_add (nonpos_mul ha (by omega)) (nonpos_mul hb (by omega)),hm⟩

/-- Exact half-plane test for the entire trajectory segment from endpoint
data alone. This is equality of the integral supporting half-planes,
not just a lower bound for the size of the board difference. -/
theorem half_plane_iff (s : State) (N : Nat) (a b C : Int) :
    (∀ j ≤ N, score a b (run s j).pos ≤ C) ↔
      score a b s.pos ≤ C ∧ score a b (run s N).pos ≤ C ∧
        ∀ p : Point, s.board p ≠ (run s N).board p → score a b p ≤ C := by
  constructor
  · intro h
    refine ⟨h 0 (Nat.zero_le _),h N (Nat.le_refl _),?_⟩
    intro p hp
    apply Classical.byContradiction
    intro hn
    apply hp
    symm
    apply untouched
    intro i hi he
    exact hn (he ▸ h i (by omega))
  · rintro ⟨hs,ht,hc⟩ i hi
    obtain ⟨j,hj,hv,hm⟩ := linear_witness s N i hi a b
    apply Int.le_trans hv
    rcases hm with he | he | he
    · rwa [he]
    · rwa [he]
    · exact hc _ he

/-- Once a fresh half-plane has been reached and exited, the trace's
maximum x is attained at a cell which still differs from its initial
color. This is true even on a non-white or infinite initial board. -/
theorem record_mark (s : State) (N : Nat) (X : Int)
    (h₀ : s.pos.1 < X) (h₁ : (run s N).pos.1 < X)
    (he : ∃ i ≤ N, X ≤ (run s i).pos.1) :
    ∃ p : Point, X ≤ p.1 ∧ s.board p ≠ (run s N).board p ∧
      ∀ j ≤ N, (run s j).pos.1 ≤ p.1 := by
  obtain ⟨i,hi,hx⟩ := he
  let f := fun t => (run s t).pos.1
  let xs := (List.range (N+1)).map f
  have hv (j : Nat) (hj : j ≤ N) : f j ∈ xs :=
    List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩
  have hne : xs ≠ [] := List.ne_nil_of_mem (hv i hi)
  obtain ⟨m,hmem,hmax⟩ := List.mem_map.mp (List.max_mem hne)
  have hm : m ≤ N := Nat.le_of_lt_succ (List.mem_range.mp hmem)
  obtain ⟨t,ht,hxt,_,hmark⟩ := northeast s N m hm
  have hu (j : Nat) (hj : j ≤ N) : f j ≤ (run s t).pos.1 := by
    apply Int.le_trans _ hxt
    change f j ≤ f m
    rw [hmax]
    exact List.le_max_of_mem (hv j hj)
  have hge := Int.le_trans hx (hu i hi)
  refine ⟨(run s t).pos,hge,?_,hu⟩
  rcases hmark with he | he | he
  · rw [he] at hge;omega
  · rw [he] at hge;omega
  · exact he

end LangtonsAnt.TraceHull

