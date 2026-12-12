import DiagonalStripFiniteCandidates

/-!
# Fresh diagonal cell bounds

Far from the initial support, the depth induction can use the first (white)
read and does not need an exception at time zero. The cheaper endpoint of a
cut edge will be used in a separate counting argument.
-/
namespace LangtonsAnt.DiagonalStrip.Fresh
open EastExcursionReplay

/-- A white initial cell, away from the initial pose and with a margin
of d columns on both sides. -/
def Clean (s : State) (p : Point) (d : Nat) : Prop :=
  ∀ q : Point, p.1 - d ≤ q.1 → q.1 ≤ p.1 + d → s.board q = false ∧ q ≠ s.pos

theorem Clean.center {s : State} {p : Point} {d : Nat} (h : Clean s p d) :
    s.board p = false ∧ p ≠ s.pos := h p (by omega) (by omega)

theorem Clean.halfturn {s : State} {p : Point} {d : Nat} (h : Clean s p d) :
    Clean (rotateState .south s) (rotatePoint .south p) d := by
  intro q hq hq'
  change -p.1 - (d : Int) ≤ q.1 at hq
  change q.1 ≤ -p.1 + (d : Int) at hq'
  obtain ⟨hw, hn⟩ := h (-q.1, -q.2) (by dsimp; omega) (by dsimp; omega)
  refine ⟨hw, ?_⟩
  intro he
  change q = (-s.pos.1, -s.pos.2) at he
  apply hn
  simp [he]

private theorem white_balance {s : State} {p : Point} (h : s.board p = false) (n : Nat) :
    (visitTimes s p n).length =
      2 * (colorTimes s p true n).length + (if (run s n).board p then 1 else 0) ∧
    (visitTimes s p n).length + (if (run s n).board p then 1 else 0) =
      2 * (colorTimes s p false n).length := by
  induction n with
  | zero => simp [h, visitTimes, colorTimes]
  | succ n ih =>
    have hf : (run s (n+1)).board p = flip (run s n).board (run s n).pos p := rfl
    rw [hf]
    unfold visitTimes colorTimes at ih ⊢
    by_cases he : (run s n).pos = p
    · cases hc : (run s n).board p <;>
        simp [he, List.range_succ, hc] at ih ⊢ <;> omega
    · have hn := Ne.symm he
      simpa [he, hn, List.range_succ] using ih

theorem color_of_arrival {s : State} {p : Point} {t : Nat} (hp : (run s t).pos = p) :
    upperColor s p = !(run s t).dir.horizontal := by
  have h := axisParity_run s t
  unfold upperColor axisParity at h ⊢
  rw [hp] at h
  cases hd : (run s t).dir.horizontal
  · simp [hd] at h ⊢
    exact h
  · simp [hd] at h ⊢
    omega


def fromAbove : Direction → Bool
  | .south | .west => true
  | .north | .east => false

def via (s : State) (p : Point) (n : Nat) (b : Nat → Bool) (flag : Bool) : List Nat :=
  (visitTimes s p n).filter (fun t => b t == flag)

theorem mem_via {s : State} {p : Point} {n t : Nat} {b : Nat → Bool} {flag : Bool} :
    t ∈ via s p n b flag ↔ t < n ∧ (run s t).pos = p ∧ b t = flag := by
  simp only [via,List.mem_filter,mem_visitTimes,beq_iff_eq,and_assoc]

private theorem via_total (s : State) (p : Point) (n : Nat) (b : Nat → Bool) :
    (via s p n b true).length + (via s p n b false).length = (visitTimes s p n).length := by
  have h := (List.filter_append_perm b (visitTimes s p n)).length_eq
  simpa [via] using h

def incoming (s : State) (t : Nat) : Bool := fromAbove (run s t).dir
def outgoing (s : State) (t : Nat) : Bool := !incoming s (t+1)

/-- A noncorner read has either the incoming edge or the outgoing edge
on the upper side. -/
private theorem wrong_side {s : State} {p : Point} {t : Nat}
    (hp : (run s t).pos = p) (hb : (run s t).board p = !upperColor s p) :
    incoming s t = true ∨ outgoing s t = true := by
  have hd : (run s (t+1)).dir = turn ((run s t).board p) (run s t).dir := by rw [← hp]; rfl
  unfold outgoing incoming
  rw [hd,hb,color_of_arrival hp]
  cases (run s t).dir <;> decide

theorem charge_edges (s : State) (p : Point) (n : Nat) :
    (colorTimes s p (!upperColor s p) n).length ≤
      (via s p n (incoming s) true).length + (via s p n (outgoing s) true).length := by
  rw [← List.length_append]
  apply (colorTimes_nodup ..).length_le_of_subset
  intro t ht
  obtain ⟨htn,hp,hb⟩ := mem_colorTimes.mp ht
  rcases wrong_side hp hb with h|h
  · exact List.mem_append_left _ (mem_via.mpr ⟨htn,hp,h⟩)
  · exact List.mem_append_right _ (mem_via.mpr ⟨htn,hp,h⟩)

/-- If both upper edges carry at most a visits, the other two carry
at most 3a (+ one if the white turn is a corner). Subtract the upper
edge on the same axis instead of discarding it. -/
theorem edge_balance (s : State) (p : Point) (n a : Nat) (hw : s.board p = false)
    (hi : (via s p n (incoming s) true).length ≤ a)
    (ho : (via s p n (outgoing s) true).length ≤ a) :
    (via s p n (incoming s) false).length ≤ 3*a + (if upperColor s p then 0 else 1) ∧
    (via s p n (outgoing s) false).length ≤ 3*a + (if upperColor s p then 0 else 1) ∧
    (visitTimes s p n).length ≤ 4*a + (if upperColor s p then 0 else 1) := by
  have h1 := white_balance hw n
  have h2 := charge_edges s p n
  have h3 := via_total s p n (incoming s)
  have h4 := via_total s p n (outgoing s)
  cases hc : (run s n).board p <;> cases hv : upperColor s p <;>
    simp only [hc, hv, Bool.not_false, Bool.not_true,
      ↓reduceIte, Bool.false_eq_true] at h1 h2 ⊢ <;> omega

private theorem transfer_in (s : State) (p : Point) (n : Nat) (hn : p ≠ s.pos) :
    (via s p n (incoming s) true).length ≤
      (via s (if upperColor s p then move p .north else move p .east) (n+1)
        (outgoing s) false).length := by
  let q := if upperColor s p then move p .north else move p .east
  let xs := via s q (n+1) (outgoing s) false
  have hsub : via s p n (incoming s) true ⊆ xs.map (· + 1) := by
    intro t ht
    obtain ⟨htn,hp,hi⟩ := mem_via.mp ht
    cases t with
    | zero => exact (hn hp.symm).elim
    | succ k =>
      refine List.mem_map.mpr ⟨k,mem_via.mpr ⟨by omega,?_,by simp only [outgoing,hi,Bool.not_true]⟩,rfl⟩
      have ha : move (run s k).pos (run s (k+1)).dir = p := hp
      dsimp only [q]
      rw [color_of_arrival hp]
      unfold incoming at hi
      cases hd : (run s (k+1)).dir <;> rw [hd] at ha hi <;>
        simp [move, fromAbove, Direction.horizontal, Prod.ext_iff] at ha hi ⊢ <;> omega
  have hnd : (via s p n (incoming s) true).Nodup := List.filter_sublist.nodup (visitTimes_nodup ..)
  simpa only [List.length_map] using hnd.length_le_of_subset hsub

private theorem transfer_out (s : State) (p : Point) (n : Nat) :
    (via s p n (outgoing s) true).length ≤
      (via s (if upperColor s p then move p .east else move p .north) (n+1)
        (incoming s) false).length := by
  let q := if upperColor s p then move p .east else move p .north
  let xs := via s q (n+1) (incoming s) false
  have hsub : via s p n (outgoing s) true ⊆ xs.map (· - 1) := by
    intro t ht
    obtain ⟨htn,hp,ho⟩ := mem_via.mp ht
    have hi : incoming s (t+1) = false := by simpa [outgoing] using ho
    refine List.mem_map.mpr ⟨t+1,mem_via.mpr ⟨by omega,?_,hi⟩,rfl⟩
    have hm : (run s (t+1)).pos = move p (turn ((run s t).board p) (run s t).dir) := by rw [← hp]; rfl
    have hd : (run s (t+1)).dir = turn ((run s t).board p) (run s t).dir := by rw [← hp]; rfl
    dsimp only [q]
    rw [hm,color_of_arrival hp]
    unfold incoming at hi
    rw [hd] at hi
    cases he : (run s t).dir <;> cases hc : (run s t).board p <;>
      simp [he, hc, fromAbove, turn, Direction.left, Direction.right, Direction.horizontal] at hi ⊢
  have hnd : (via s p n (outgoing s) true).Nodup := List.filter_sublist.nodup (visitTimes_nodup ..)
  simpa only [List.length_map] using hnd.length_le_of_subset hsub

private theorem upper_flip {s : State} {p q : Point} (h : weight q = weight p + 1) :
    upperColor s q = !upperColor s p := by
  have ha : axisParity s = 0 ∨ axisParity s = 1 := by unfold axisParity; omega
  unfold upperColor
  by_cases hq : weight q % 2 = axisParity s
  · simp [hq, show weight p % 2 ≠ axisParity s by omega]
  · simp [hq, show weight p % 2 = axisParity s by omega]


theorem upper_halfturn (s : State) (p : Point) :
    upperColor (rotateState .south s) (rotatePoint .south p) = upperColor s p := by
  simp only [upperColor, rotateState, rotatePoint, axisParity, weight, rotateDir]
  congr 1
  apply propext
  have hd : ∀ d : Direction, d.right.right.horizontal = d.horizontal := by
    intro d; cases d <;> rfl
  simp only [hd]
  omega

/-- At a cell of depth d with arrival axis v (true = vertical), the
maximum load on one edge facing away from the upper wall. -/
def edge : Nat → Bool → Nat
  | 0, v => if v then 0 else 1
  | d+1, v => 3 * edge d (!v) + if v then 0 else 1

def depth : Nat → Bool → Nat
  | 0, v => if v then 0 else 1
  | d+1, v => 4 * edge d (!v) + if v then 0 else 1

theorem loads_upper (s : State) (H : Int) (hH : ∀ t, weight (run s t).pos ≤ H)
    (d : Nat) (p : Point) (hp : weight p = H-d)
    (hf : Clean s p d) (n : Nat) :
    (via s p n (incoming s) false).length ≤ edge d (upperColor s p) ∧
    (via s p n (outgoing s) false).length ≤ edge d (upperColor s p) ∧
    (visitTimes s p n).length ≤ depth d (upperColor s p) := by
  induction d generalizing p n with
  | zero =>
    have hzero (q : Point) (hq : weight q = weight p + 1) (b : Nat → Bool) :
        (via s q (n+1) b false).length ≤ 0 := by
      have hav : via s q (n+1) b false = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro t ht
        have hh := hH t
        rw [(mem_via.mp ht).2.1] at hh
        omega
      rw [hav]
      exact Nat.le_refl _
    have hu := edge_balance s p n 0 hf.center.1
      (Nat.le_trans (transfer_in s p n hf.center.2) (hzero _ (by split <;> simp only [move,weight] <;> omega) _))
      (Nat.le_trans (transfer_out s p n) (hzero _ (by split <;> simp only [move,weight] <;> omega) _))
    simpa only [edge,depth,Nat.mul_zero,Nat.zero_add] using hu
  | succ d ih =>
    have hi (q : Point) (hw : weight q = weight p+1) (hx : p.1 ≤ q.1 ∧ q.1 ≤ p.1+1) :
        (via s q (n+1) (incoming s) false).length ≤ edge d (!upperColor s p) ∧
        (via s q (n+1) (outgoing s) false).length ≤ edge d (!upperColor s p) := by
      have hc : Clean s q d := by
        intro r h h'
        exact hf r (by omega) (by omega)
      have h := ih q (by omega) hc (n+1)
      rw [upper_flip hw] at h
      exact ⟨h.1,h.2.1⟩
    rw [edge,depth]
    apply edge_balance _ _ _ _ hf.center.1
    · apply Nat.le_trans (transfer_in s p n hf.center.2)
      exact (hi _ (by split <;> simp only [move,weight] <;> omega)
        (by split <;> simp only [move] <;> omega)).2
    · apply Nat.le_trans (transfer_out s p n)
      exact (hi _ (by split <;> simp only [move,weight] <;> omega)
        (by split <;> simp only [move] <;> omega)).1

theorem visits_upper (s : State) (H : Int) (hH : ∀ t, weight (run s t).pos ≤ H)
    (d : Nat) (p : Point) (hp : weight p = H-d)
    (hf : Clean s p d) (n : Nat) :
    (visitTimes s p n).length ≤ depth d (upperColor s p) :=
  (loads_upper s H hH d p hp hf n).2.2

theorem visits_lower (s : State) (B : Int) (hB : ∀ t, B ≤ weight (run s t).pos)
    (d : Nat) (p : Point) (hp : weight p = B+d)
    (hf : Clean s p d) (n : Nat) :
    (visitTimes s p n).length ≤ depth d (upperColor s p) := by
  rw [← visitTimes_half_turn, ← upper_halfturn]
  apply visits_upper _ (-B) _ _ _ _ hf.halfturn
  · intro t
    rw [rotate_run]
    have h := hB t
    change -(run s t).pos.1 + -(run s t).pos.2 ≤ -B
    unfold weight at h
    omega
  · change -p.1 + -p.2 = -B - (d : Int)
    unfold weight at hp
    omega

#print axioms charge_edges
#print axioms edge_balance
#print axioms loads_upper
#print axioms visits_lower
end LangtonsAnt.DiagonalStrip.Fresh
