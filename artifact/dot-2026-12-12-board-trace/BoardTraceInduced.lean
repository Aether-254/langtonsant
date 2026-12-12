import BoardTraceDistance

/-!
# A Langton orbit projects to an induced path in the board cube

Board snapshots never repeat. More strongly, two snapshots differing
in exactly one cell must be consecutive. These statements hold on
infinite as well as finite-support initial boards.
-/
namespace LangtonsAnt.BoardTrace

/-- A midpoint and the conserved checker/axis sector fix the orientation.
The two reversed poses on the same edge have opposite sectors. The
version with error one applies when the two arrival axes coincide. -/
theorem pose_of_near {s t : State} (ha : axisParity s = axisParity t)
    (hx : ((middle t).1 - (middle s).1).natAbs ≤ 1)
    (hy : ((middle t).2 - (middle s).2).natAbs ≤ 1)
    (he : s.dir.horizontal = t.dir.horizontal) :
    s.pos = t.pos ∧ s.dir = t.dir := by
  rw [Prod.ext_iff]
  cases hd : s.dir <;> cases hf : t.dir <;>
    simp [axisParity,weight,middle,hd,hf,move,Direction.horizontal] at ha hx hy he ⊢ <;>
    omega

theorem pose_of_middle {s t : State} (ha : axisParity s = axisParity t)
    (hm : middle s = middle t) : s.pos = t.pos ∧ s.dir = t.dir := by
  apply pose_of_near ha <;> try simp [hm]
  have hx := congrArg Prod.fst hm
  cases hd : s.dir <;> cases hf : t.dir <;>
    simp [middle,hd,hf,move,Direction.horizontal] at hx ⊢ <;> omega

theorem no_state_return (s : State) {n : Nat} (hn : 0 < n) : run s n ≠ s := by
  intro he
  let cells := (List.range n).map fun k => (run s k).pos
  have hc : ∀ j, (run s j).pos ∈ cells := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases hj : j < n
      · exact List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
      have hk := ih (j-n) (by omega)
      have hr : run s j = run s (j-n) := by
        calc
          run s j = run s (n+(j-n)) := by rw [show n+(j-n) = j by omega]
          _ = run s (j-n) := by rw [run_add,he]
      rw [hr]
      exact hk
  obtain ⟨j,hj⟩ := escapes_finite_set s cells
  exact hj (hc j)

theorem no_board_return (s : State) {n : Nat} (hn : 0 < n) : (run s n).board ≠ s.board := by
  intro hb
  have hc : Covers s.board (run s n).board [] := by
    intro p hp
    exact (hp (congrFun hb.symm p)).elim
  have hm : middle s = middle (run s n) := by
    have hx := midpoint_distance false s n (List.nodup_nil) hc
    have hy := midpoint_distance true s n (List.nodup_nil) hc
    simp only [coord,Bool.false_eq_true,↓reduceIte,List.length_nil] at hx hy
    apply Prod.ext <;> omega
  obtain ⟨hp,hd⟩ := pose_of_middle (axisParity_run s n).symm hm
  have eq_state : ∀ a b : State, b.board = a.board → a.pos = b.pos → a.dir = b.dir → b = a := by
    intro a b; cases a; cases b; simp; intros; simp_all
  exact no_state_return s hn (eq_state s (run s n) hb hp hd)

/-- On every orbit, the board alone identifies the time and hence the
full state. -/
theorem board_injective (s : State) {m n : Nat}
    (h : (run s m).board = (run s n).board) : m = n := by
  rcases Nat.lt_trichotomy m n with hlt | he | hgt
  · apply False.elim
    apply no_board_return (run s m) (n:=n-m) (by omega)
    rw [← run_add,show m+(n-m) = n by omega,h]
  · exact he
  · apply False.elim
    apply no_board_return (run s n) (n:=m-n) (by omega)
    rw [← run_add,show n+(m-n) = m by omega,h]

theorem clip_parity (s : State) (b : Bool) (X : Int) :
    clip (coord b (middle s)) X % 2 =
      if s.dir.horizontal = b ∧ coord b s.pos = X then 1 else 0 := by
  cases b <;> cases hd : s.dir <;>
    simp [middle,coord,hd,move,clip,remainder,Direction.horizontal] <;>
    first | omega | split <;> omega

private theorem dye_singleton (s : State) (q : Point) :
    stripe false q.1 s.board (flip s.board q) [q] = turnSign (s.board q) * checkerSign q := by
  change dye false q.1 s.board (flip s.board q) q + 0 = _
  cases hc : s.board q <;> simp [dye,change,turnSign,delta,coord,hc]

/-- Every one-cell change between two snapshots is at one of the two
head positions. -/
theorem one_flip_location (s : State) {n : Nat} {q : Point}
    (hb : (run s n).board = flip s.board q) :
    s.pos = q ∨ (run s n).pos = q := by
  let t := run s n
  have hc : Covers s.board t.board [q] := by
    intro p hp
    by_cases he : p = q
    · simp [he]
    · have hx : t.board p = s.board p := (congrFun hb p).trans (flip_other _ he)
      exact (hp hx.symm).elim
  have hn : [q].Nodup := by simp
  have hx : ((middle t).1 - (middle s).1).natAbs ≤ 1 := midpoint_distance false s n hn hc
  have hy : ((middle t).2 - (middle s).2).natAbs ≤ 1 := midpoint_distance true s n hn hc
  have ha : axisParity s = axisParity t := (axisParity_run s n).symm
  have hd : s.dir.horizontal ≠ t.dir.horizontal := by
    intro he
    obtain ⟨hp,hh⟩ := pose_of_near ha hx hy he
    have hr : ray false q.1 t = ray false q.1 s := by simp [ray,hp,hh]
    have hm : (ray false q.1 t - ray false q.1 s +
        stripe false q.1 s.board t.board [q]) % 4 = 0 :=
      stripe_run false q.1 s n hn hc
    rw [hr,show t.board = flip s.board q from hb,dye_singleton] at hm
    rcases checkerSign_eq_one_or_neg_one q with h | h <;>
      cases hq : s.board q <;> simp [turnSign,h,hq] at hm
  have hi (b : Bool) (X : Int) (hX : coord b q ≠ X) :
      (if t.dir.horizontal = b ∧ coord b t.pos = X then (1:Int) else 0) =
      (if s.dir.horizontal = b ∧ coord b s.pos = X then (1:Int) else 0) := by
    have hl : (clip (coord b (middle t)) X - clip (coord b (middle s)) X).natAbs ≤
        tally b X [q] := stripe_distance b X s n hn hc
    rw [show tally b X [q] = 0 by simp [tally,hX]] at hl
    rw [← clip_parity,← clip_parity]
    omega
  have hs : coord s.dir.horizontal q = coord s.dir.horizontal s.pos := by
    apply Classical.byContradiction
    intro he
    have := hi _ _ he
    simp [Ne.symm hd] at this
  have ht : coord t.dir.horizontal q = coord t.dir.horizontal t.pos := by
    apply Classical.byContradiction
    intro he
    have := hi _ _ he
    simp [hd] at this
  change s.pos = q ∨ t.pos = q
  rw [Prod.ext_iff,Prod.ext_iff]
  clear hi
  cases hd₁ : s.dir.horizontal <;> cases hd₂ : t.dir.horizontal <;>
    simp [coord,hd₁,hd₂,axisParity,weight] at hs ht hd ha <;>
    cases ha₁ : s.dir <;> cases ha₂ : t.dir <;>
    simp [middle,ha₁,ha₂,move,Direction.horizontal] at hx hy hd₁ hd₂ <;> omega

theorem one_flip_time (s : State) {n : Nat} {q : Point}
    (hb : (run s n).board = flip s.board q) : n = 1 := by
  rcases one_flip_location s hb with hs | ht
  · apply board_injective s
    change (run s n).board = flip s.board s.pos
    rw [hs,hb]
  · have he : (run s (n+1)).board = (run s 0).board := by
      change flip (run s n).board (run s n).pos = s.board
      rw [ht,hb,flip_twice]
    have := board_injective s he
    omega

/-- Viewed as vertices of the Hamming graph, the boards form a path
with no chords. -/
theorem board_induced (s : State) (m n : Nat) :
    (∃ q, (run s n).board = flip (run s m).board q) ↔ n = m+1 ∨ m = n+1 := by
  constructor
  · rintro ⟨q,hq⟩
    by_cases h : m ≤ n
    · have he : (run (run s m) (n-m)).board = flip (run s m).board q := by
        rw [← run_add,show m+(n-m) = n by omega,hq]
      have := one_flip_time _ he
      omega
    · have he : (run (run s n) (m-n)).board = flip (run s n).board q := by
        rw [← run_add,show n+(m-n) = m by omega,hq,flip_twice]
      have := one_flip_time _ he
      omega
  · rintro (hn | hm)
    · subst n; exact ⟨(run s m).pos,rfl⟩
    · subst m
      refine ⟨(run s n).pos,?_⟩
      exact (flip_twice _ _).symm

end LangtonsAnt.BoardTrace

