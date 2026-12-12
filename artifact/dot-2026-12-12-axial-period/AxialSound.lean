import AxialMacro

/-!
Soundness of the positive half-plane projection. The checks need only
necessary conditions: unused time on return is kept, and time is reset
at the first target, but neither tracked cells nor cut counts are reset.
-/

namespace LangtonsAnt.AxialScan

def face (e : Bool) : Direction := if e then .east else .west

theorem two_turns (a b e : Bool) :
    turn b (turn a (face e)) = face (horiz e a b) := by
  cases a <;> cases b <;> cases e <;> rfl

variable {s : State} {r m g k n l bits x y z : Nat} {e a b : Bool}

theorem pair_step (h : Window s r m g k n l)
    (hx : s.pos.1 = (x:Int)) (hy : s.pos.2+64 = (y:Int)) (he : s.dir = face e)
    (ha : Agree s.board bits)
    (hc : a = bits.testBit (128*x+y)) (hz : z = vert y e a)
    (hd : b = bits.testBit (128*x+z)) :
    (qrun s 1).dir = face (horiz e a b) ∧
    (qrun s 1).pos.2 + 64 = (z:Int) ∧
    (qrun s 1).pos.1 = (if horiz e a b then (x:Int)+1 else (x:Int)-1) ∧
    Agree (qrun s 1).board (bits ^^^ 2^(128*x+y) ^^^ 2^(128*x+z)) := by
  have hr := h.limit
  have hu := h.y_range
  have hbox : Box s.pos := by unfold Box; omega
  have hs : slot s.pos = 128*x+y := by unfold slot; omega
  have hcol : s.board s.pos = a := by rw [ha _ hbox, hs, hc]
  have hdir : (step s).dir = turn a (face e) := by
    change turn (s.board s.pos) s.dir = _
    rw [hcol, he]
  have hpos : (step s).pos = move s.pos (turn a (face e)) := by
    rw [← hdir]; rfl
  have hxy : (step s).pos.1 = (x:Int) ∧ (step s).pos.2+64 = (z:Int) ∧
      s.pos ≠ (step s).pos ∧ Box (step s).pos := by
    rw [hpos, hz]
    cases e <;> cases a <;>
      simp only [move, face, turn, Direction.left, Direction.right, Bool.false_eq_true,
        ↓reduceIte, vert, beq_iff_eq, Bool.true_eq_false, Box] <;>
      refine ⟨hx, by omega, ?_, by omega, by omega, by omega⟩ <;>
      intro hne <;> have hh := congrArg Prod.snd hne <;> simp only at hh <;> omega
  have ht : slot (step s).pos = 128*x+z := by unfold slot; omega
  have hb : (step s).board (step s).pos = b := by
    change flip s.board s.pos (step s).pos = b
    rw [flip_other _ (Ne.symm hxy.2.2.1), ha _ hxy.2.2.2, ht, hd]
  have hd' : (qrun s 1).dir = face (horiz e a b) := by
    change turn ((step s).board (step s).pos) (step s).dir = _
    rw [hb, hdir, two_turns]
  have hm : (qrun s 1).pos = move (step s).pos (qrun s 1).dir := rfl
  refine ⟨hd', ?_, ?_, ?_⟩
  · rw [hm, hd']
    cases horiz e a b <;> exact hxy.2.1
  · rw [hm, hd']
    cases horiz e a b <;> simp [move, face, hxy.1]
  · rw [← hs, ← ht]
    exact agree_flip (agree_flip ha hbox) hxy.2.2.2

theorem exit_spends (hs : s.dir.horizontal = true) (hx : s.pos.1 = 0)
    (hw : (qrun s 1).dir = .west) : 1 ≤ tally (line 0) s (2*1) := by
  have hb := (qstep _ hs).1
  rw [hx] at hb
  change 1 ≤ tally (line 0) s 1 + line 0 (step s)
  have hw' : west (step s) = 1 := by
    rw [qone] at hw
    unfold west
    rw [hw, ite_eq_left rfl]
  rw [line, ite_eq_left hb, hw']
  omega

def Possible (k : Nat) : Stop → Prop
  | .openPath => True
  | .dead => False
  | .cut q => 1 ≤ k ∧ ∃ i, i < count q ∧ Supports (k-1) (jump q i)

theorem walk_sound (fuel : Nat) (h : Window s r m g k n l)
    (hx : s.pos.1 = (x:Int)) (hy : s.pos.2+64 = (y:Int))
    (he : s.dir = face e) (ha : Agree s.board bits) :
    Possible k (walk fuel x y e r m bits g) := by
  induction fuel generalizing s r m g n l bits x y e with
  | zero => exact True.intro
  | succ fuel ih =>
    rw [walk]
    split
    · rename_i hg
      rw [beq_iff_eq] at hg
      have hn : n = 0 := h.goal.mp (by omega)
      subst n
      have hl := h.last
      rw [qzero] at hl
      have hy0 : y = 64 := by rw [hl] at hy; dsimp only at hy; omega
      rw [ite_eq_left (show (y == 64) = true by rw [beq_iff_eq]; exact hy0)]
      split
      · rename_i h4
        rw [beq_iff_eq] at h4
        rw [h4] at h
        exact ih h.second hx hy he ha
      · exact True.intro
    · rename_i hg
      rw [beq_iff_eq] at hg
      have hn : 1 ≤ n := by
        have := h.goal
        omega
      let v := max x m
      have hm : m ≤ v := Nat.le_max_right _ _
      have hj : ∀ i, i < 1 → (qrun s i).pos.1 ≤ (v:Int) := by
        intro i hi
        rw [show i = 0 by omega, qzero]
        unfold v
        omega
      have hneed := h.deadline hm
      have hdist := h.y_range
      have htest : (Nat.ble (need g v) (r+x) && Nat.ble y (64+r) &&
          Nat.ble 64 (y+r)) = true := by
        simp only [Bool.and_eq_true, Nat.ble_eq]; omega
      dsimp only
      rw [htest]
      simp only [↓reduceIte]
      let a := bits.testBit (128*x+y)
      let z := vert y e a
      let b := bits.testBit (128*x+z)
      let u := bits ^^^ 2^(128*x+y) ^^^ 2^(128*x+z)
      change Possible k (if horiz e a b then walk fuel (x+1) z true (r-1) v u g
        else if x == 0 then .cut ⟨z,r-1,v,u,g⟩
        else walk fuel (x-1) z false (r-1) v u g)
      obtain ⟨hd', hy', hx', ha'⟩ := pair_step h hx hy he ha
        (a := a) (z := z) (b := b) rfl rfl rfl
      have h' := (h.advance hn (Nat.le_refl 1) hm hj (Nat.zero_le _)).2
      rw [Nat.sub_zero] at h'
      cases hh : horiz e a b <;> rw [hh] at hd' hx'
      · simp only [Bool.false_eq_true, ↓reduceIte] at hx' ⊢
        split
        · rename_i hx0
          rw [beq_iff_eq] at hx0
          have hw := exit_spends h.axis (by omega) hd'
          obtain ⟨hk, h''⟩ := h.advance hn (Nat.le_refl 1) hm hj hw
          exact ⟨hk, jump_supports (q := ⟨z,r-1,v,u,g⟩) h'' (by omega) hy' ha'⟩
        · rename_i hx0
          rw [beq_iff_eq] at hx0
          exact ih h' (by omega) hy' hd' ha'
      · simp only [↓reduceIte] at hx' ⊢
        exact ih h' (by omega) hy' hd' ha'

theorem launch_sound {q : Node} (h : Supports k q) : Possible k (launch q) := by
  obtain ⟨s, hx, hy, hd, ha, n, l, hw⟩ := h
  exact walk_sound 110 hw hx hy hd ha

theorem verify_sound {q : Node} (hv : verify k q = true) : ¬ Supports k q := by
  induction k generalizing q with
  | zero =>
    intro hs
    have hp := launch_sound hs
    rw [verify] at hv
    cases ht : launch q <;> rw [ht] at hv hp <;> simp only [Possible, Stop.pass] at hv hp <;>
      first | contradiction | omega
  | succ k ih =>
    intro hs
    have hp := launch_sound hs
    rw [verify] at hv
    rw [Bool.and_eq_true, every_spec] at hv
    cases ht : launch q with
    | dead => rw [ht] at hp; exact hp
    | openPath => rw [ht] at hv; exact Bool.false_ne_true hv.1
    | cut a =>
      rw [ht] at hp hv
      obtain ⟨_, i, hi, hs'⟩ := hp
      exact ih (hv.2 i hi) hs'

end LangtonsAnt.AxialScan

