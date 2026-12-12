import SearchNode

/-! Prefix feasibility from the common strip, the record peak, and
exact alternating-axis displacement bounds to the final north pose. -/
namespace LangtonsAnt.DiagonalStrip.Fresh.Search

def bias (d : Direction) : Int := if d.horizontal then 1 else 0

theorem reach (s : State) (n : Nat) :
    let q := run s n
    let h := (n:Int) - bias s.dir + bias q.dir
    let k := (n:Int) + bias s.dir - bias q.dir
    2*(q.pos.1 - s.pos.1) ≤ h ∧ 2*(s.pos.1 - q.pos.1) ≤ h ∧
    2*(q.pos.2 - s.pos.2) ≤ k ∧ 2*(s.pos.2 - q.pos.2) ≤ k := by
  induction n with
  | zero => simp only [run_zero,Int.natCast_zero]; omega
  | succ n ih =>
    have hu (u : State) :
        let q := step u
        let h := 1-bias u.dir+bias q.dir
        let k := 1+bias u.dir-bias q.dir
        2*(q.pos.1 - u.pos.1) ≤ h ∧ 2*(u.pos.1 - q.pos.1) ≤ h ∧
        2*(q.pos.2 - u.pos.2) ≤ k ∧ 2*(u.pos.2 - q.pos.2) ≤ k := by
      obtain ⟨b,x,d⟩ := u
      cases d <;> cases h : b x <;>
        simp [step,bias,turn,h,move,Direction.left,Direction.right,Direction.horizontal] <;> omega
    have hh := hu (run s n)
    rw [run_succ]
    dsimp only at ih hh ⊢
    omega

/-- All feasible magnitudes d must belong to this interval. Horizontal
and vertical moves have different budgets when the current axis is
horizontal. Integer division deliberately rounds down. -/
def lowerD (a : Node) (k : Nat) : Int :=
  max (max 2 ((a.peak+1)/2))
    (max (-a.pos.1-((k:Int)-bias a.dir)/2) (a.pos.2-((k:Int)+bias a.dir)/2))

def upperD (a : Node) (k : Nat) : Int :=
  min (↑((a.size+k)/8) : Int)
    (min (-a.pos.1+((k:Int)-bias a.dir)/2) (a.pos.2+((k:Int)+bias a.dir)/2))

def possible (W : Nat) (a : Node) (k : Nat) : Bool :=
  decide (a.high-a.low ≤ (W:Int) ∧ lowerD a k ≤ upperD a k)

variable {W p i k : Nat} {s : State} {w : Nat → Bool} {a : Node}

theorem Seed.end_pose (h : Seed W p w s) :
    (run s p).pos = (-(magnitude p w : Int),(magnitude p w : Int)) ∧
      (run s p).dir = .north := by
  have hh := h.finish 0 (Nat.le_refl _)
  simp only [Nat.zero_add,run_zero,h.pos,h.dir,Int.zero_add] at hh
  exact hh

theorem Follows.interval (h : Seed W p w s) (ha : Follows s w i a)
    (hi : i ≤ p) (hk : p ≤ i+k) :
    lowerD a k ≤ (magnitude p w : Int) ∧ (magnitude p w : Int) ≤ upperD a k := by
  have hu := reach (run s i) (p-i)
  dsimp only at hu
  rw [← run_add,Nat.add_sub_of_le hi,h.end_pose.1,h.end_pose.2,
      show bias .north = 0 by rfl,← ha.pos,← ha.dir] at hu
  have h1 := h.root.nonunit
  have h2 := h.root.low
  obtain ⟨j,hj,hj'⟩ := ha.peak
  have h3 := h.peak j (Nat.le_trans hj hi)
  unfold lowerD upperD
  rw [ha.size]
  omega

theorem Follows.possible (h : Seed W p w s) (ha : Follows s w i a)
    (hi : i ≤ p) (hk : p ≤ i+k) : Search.possible W a k = true := by
  obtain ⟨j,hj⟩ := ha.low
  obtain ⟨l,hl⟩ := ha.high
  have hh := ha.interval h hi hk
  unfold Search.possible
  rw [hj,hl]
  exact decide_eq_true ⟨h.strip l j,Int.le_trans hh.1 hh.2⟩

#print axioms Follows.possible
end LangtonsAnt.DiagonalStrip.Fresh.Search
