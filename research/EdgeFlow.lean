import ObliqueEdges

/-!
Count traversals of one undirected edge. At a completed visit to p, one
horizontal and one vertical edge are used. Pairing the alternating colors
pays for the two lower edges from the two upper ones, with coefficient
sum three rather than four. There is no hypothesis on the end of the run.
-/
namespace LangtonsAnt.Oblique.Flow
open DiagonalStrip

variable {s : State} {p q : Point} {t n : Nat}

def uses (s : State) (p q : Point) (t : Nat) : Prop :=
  ((run s t).pos = p ∧ (run s (t+1)).pos = q) ∨
  ((run s t).pos = q ∧ (run s (t+1)).pos = p)

instance (s : State) (p q : Point) (t : Nat) : Decidable (uses s p q t) := by
  unfold uses;infer_instance

def count (s : State) (p q : Point) (n : Nat) :=
  ((List.range n).filter (fun t => decide (uses s p q t))).length

theorem symmetric (s : State) (p q : Point) (n : Nat) :
    count s p q n = count s q p n := by
  have h (t : Nat) : uses s p q t = uses s q p t := propext or_comm
  simp only [count,h]

theorem absent (h : ¬seen s p) (q : Point) (n : Nat) : count s p q n = 0 := by
  have hp (i : Nat) : (run s i).pos ≠ p := fun e => h ⟨i,e⟩
  have hh (i : Nat) : ¬uses s p q i := by
    simp only [uses,hp,false_and,and_false,or_self,not_false_eq_true]
  simp [count,hh]

theorem count_succ (s : State) (p q : Point) (n : Nat) :
    count s p q (n+1) = count s p q n + if uses s p q n then 1 else 0 := by
  by_cases h : uses s p q n <;> simp [count,List.range_succ,h]

/-- Complete the last visit to p before balancing the edges. -/
def full (s : State) (p q : Point) (n : Nat) :=
  if (run s n).pos = p then count s p q (n+1) else count s p q n

theorem sandwich (s : State) (p q : Point) (n : Nat) :
    count s p q n ≤ full s p q n ∧ full s p q n ≤ count s p q (n+1) := by
  unfold full
  rw [count_succ]
  split <;> omega

private theorem moves (s : State) (n : Nat) : (run s (n+1)).pos ≠ (run s n).pos := by
  change move _ (run s (n+1)).dir ≠ _
  cases (run s (n+1)).dir <;> simp [move,Prod.ext_iff] <;> omega

def pair (x y q : Point) : Nat :=
  (if x=q then 1 else 0) + (if y=q then 1 else 0)

theorem full_hit (hp : (run s (n+1)).pos=p) (q : Point) :
    full s p q (n+1) = full s p q n + pair (run s n).pos (run s (n+2)).pos q := by
  have hx : (run s n).pos ≠ p := by rw [←hp];exact (moves s n).symm
  have hy : (run s (n+1+1)).pos ≠ p := by rw [←hp];exact moves s (n+1)
  simp only [full,hp,hx,↓reduceIte,count_succ,uses,hy,pair]
  simp [Nat.add_assoc] <;> rfl

theorem full_miss (hp : (run s (n+1)).pos ≠ p) (q : Point) :
    full s p q (n+1) = full s p q n := by
  by_cases h : (run s n).pos=p
  · simp only [full,h,hp,↓reduceIte]
  simp only [full,h,hp,↓reduceIte]
  rw [count_succ,ite_eq_right (show ¬uses s p q n from
    fun e => e.elim (fun a => h a.1) (fun a => hp a.2)),Nat.add_zero]

def credit (b u : Bool) : Nat := if b=u then 1 else 0

private theorem local_turn (x : Point) (d : Direction) (b : Bool) :
    let z := move x d
    let y := move z (turn b d)
    let f := fun dir => pair x y (move z dir)
    let u := !d.horizontal
    f .south + credit (!b) u ≤ f .north + 2*f .east + credit b u ∧
    f .west + credit (!b) u ≤ 2*f .north + f .east + credit b u ∧
    f .north + credit (!b) u ≤ f .south + 2*f .west + credit b u ∧
    f .east + credit (!b) u ≤ 2*f .south + f .west + credit b u := by
  obtain ⟨x,y⟩ := x
  cases d <;> cases b <;>
    simp (disch:=omega) [pair,credit,Direction.horizontal,move,turn,Direction.left,
      Direction.right,Prod.ext_iff,ite_eq_right]

theorem axis (hp : (run s t).pos=p) : upperColor s p = !(run s t).dir.horizontal := by
  have h := axisParity_run s t
  unfold upperColor axisParity at h ⊢
  rw [hp] at h
  cases hd : (run s t).dir.horizontal
  · simp [hd] at h ⊢;exact h
  · simp [hd] at h ⊢;omega

private theorem account (h₀ : s.pos ≠ p) (n : Nat) :
    let f := fun d => full s p (move p d) n
    let a := credit (s.board p) (upperColor s p)
    let b := credit ((run s (n+1)).board p) (upperColor s p)
    f .south + b ≤ f .north + 2*f .east + a ∧
    f .west + b ≤ 2*f .north + f .east + a ∧
    f .north + b ≤ f .south + 2*f .west + a ∧
    f .east + b ≤ 2*f .south + f .west + a := by
  dsimp only
  induction n with
  | zero =>
    have h : (run s 1).board p = s.board p := by
      change flip s.board s.pos p = _
      simp [flip,Ne.symm h₀]
    rw [h]
    simp [full,run_zero,h₀,count]
  | succ n ih =>
    have hb : (run s (n+1+1)).board p =
        flip (run s (n+1)).board (run s (n+1)).pos p := rfl
    rw [hb]
    by_cases hp : (run s (n+1)).pos=p
    · have hx := local_turn (run s n).pos (run s (n+1)).dir ((run s (n+1)).board p)
      dsimp only at hx
      have hm : move (run s n).pos (run s (n+1)).dir = p := hp
      have hy : move p (turn ((run s (n+1)).board p) (run s (n+1)).dir) =
          (run s (n+2)).pos := by rw [←hp];rfl
      rw [hm,hy,←axis hp] at hx
      simp only [full_hit hp,flip,hp,↓reduceIte]
      omega
    · simpa only [full_miss hp,flip,Ne.symm hp,↓reduceIte] using ih

theorem upper_charge (h₀ : s.pos ≠ p) (n : Nat) :
    let N := count s p (move p .north) (n+1)
    let E := count s p (move p .east) (n+1)
    let a := credit (s.board p) (upperColor s p)
    count s p (move p .south) n ≤ N+2*E+a ∧ count s p (move p .west) n ≤ 2*N+E+a := by
  have := account h₀ n
  have := sandwich s p (move p .north) n
  have := sandwich s p (move p .east) n
  have := sandwich s p (move p .south) n
  have := sandwich s p (move p .west) n
  dsimp only at *
  omega

theorem lower_charge (h₀ : s.pos ≠ p) (n : Nat) :
    let S := count s p (move p .south) (n+1)
    let W := count s p (move p .west) (n+1)
    let a := credit (s.board p) (upperColor s p)
    count s p (move p .north) n ≤ S+2*W+a ∧ count s p (move p .east) n ≤ 2*S+W+a := by
  have := account h₀ n
  have := sandwich s p (move p .north) n
  have := sandwich s p (move p .east) n
  have := sandwich s p (move p .south) n
  have := sandwich s p (move p .west) n
  dsimp only at *
  omega

#print axioms upper_charge
#print axioms lower_charge
end LangtonsAnt.Oblique.Flow
