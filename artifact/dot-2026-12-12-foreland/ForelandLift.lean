import ForelandPivot

/-!
# Clock lifting by strong induction on the remaining duration

The only call at the new coefficient restarts strictly later.
The previous coefficient is used on an arbitrary prefix, never
as a substitute assumption at the new one.
-/
namespace LangtonsAnt.Foreland
set_option maxHeartbeats 860000
variable {F : Point → Int} {s : State} {p q : Point}
  {i j k n N B C L a b : Nat} {h : Int}

variable {K : Nat → Nat}

theorem Clock.lift (w : Clock F a C) (g : Slope F) (u : Local F L K) (v : a+1≤L) :
    Clock F (a+1) (max C (K (a*(C+a)))) := by
  intro s N z
  induction N using Nat.strongRecOn generalizing s with
  | ind N ih =>
    by_cases e : Early s N (a*(C+a))
    · exact u.pay v e (Nat.le_max_right _ _)
    obtain ⟨i,l,x,b⟩ : ∃ i<N, s.board (run s i).pos=true ∧ a*(C+a)<i := by
      apply Classical.byContradiction
      intro h
      exact e fun i l x => Nat.le_of_not_lt fun b => h ⟨i,l,x,b⟩
    rcases w.pivot g z l (z _ l x) (Nat.le_of_lt b) with d|⟨j,p,q,t,y⟩
    · omega
    have r := ih (N-j) (by omega) (run s j) t
    have eq : height F (run s j) (N-j)=height F s N := by
      unfold height
      rw [←run_add,show j+(N-j)=N by omega]
    rw [eq,show F (run s j).pos=height F s j by rfl] at r
    rw [show height F s N-F s.pos=(height F s N-height F s j)+(height F s j-F s.pos)
      by omega,Int.mul_add]
    omega

/-- The coefficient starts at one. The recursive allowance
at coefficient a+1 uses the allowance at coefficient a. -/
def fee (K : Nat → Nat) : Nat → Nat
  | 0 => 0
  | a+1 => if a=0 then 0 else max (fee K a) (K (a*(fee K a+a)))

theorem Local.clock (u : Local F L K) (g : Slope F) (l : a≤L) : Clock F a (fee K a) := by
  induction a with
  | zero =>
    intro s N z
    simp [fee]
  | succ a ih =>
    by_cases v : a=0
    · rw [v]
      exact g.start
    rw [fee,ite_eq_right v]
    exact (ih (by omega)).lift g u l

#print axioms Clock.lift
#print axioms Local.clock
end LangtonsAnt.Foreland
