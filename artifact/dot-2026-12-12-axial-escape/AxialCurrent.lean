import DiagonalStripVisits

/-!
# An edge-current inequality for the Langton ant

At any cell, recorded visits have a single arrival axis. Each incidence uses
one horizontal and one vertical port. Visits of one of the two alternating
colors necessarily use the east or the north port. Thus the difference of
the two horizontal port counts is controlled by twice the north count,
*without* a factor two on the horizontal propagation. This distinction is
essential when summing over a long row. No support hypothesis is used.
-/
namespace LangtonsAnt.AxialCurrent
open DiagonalStrip

def opp : Direction → Direction
  | .north => .south
  | .south => .north
  | .east => .west
  | .west => .east

def incoming (p : Point) (d : Direction) (s : State) : Nat :=
  if s.pos = p ∧ s.dir = opp d then 1 else 0

def outgoing (p : Point) (d : Direction) (s : State) : Nat :=
  if s.pos = p ∧ (step s).dir = d then 1 else 0

/-- Number of turns at p during times [0,n) using port d. This includes
the virtual arrival at time zero but excludes the arrival at time n. -/
def port (s : State) (p : Point) (d : Direction) : Nat → Nat
  | 0 => 0
  | n+1 => port s p d n + incoming p d (run s n) + outgoing p d (run s n)

theorem incoming_step (p : Point) (d : Direction) (s : State) :
    incoming (move p d) (opp d) (step s) = outgoing p d s := by
  have hi : (step s).pos = move s.pos (step s).dir := rfl
  have hd : opp (opp d) = d := by cases d <;> rfl
  unfold incoming outgoing
  rw [hi,hd]
  by_cases he : (step s).dir = d
  · obtain ⟨x,y⟩ := p
    simp only [he,and_true]
    cases d <;> simp [move,Prod.ext_iff] <;> omega
  · simp [he]

/-- The port counts on the two sides of a single edge agree exactly
after restoring the missing terminal and removing the initial arrivals. -/
theorem port_balance (s : State) (p : Point) (d : Direction) (n : Nat) :
    port s p d n + incoming p d (run s n) + incoming (move p d) (opp d) s =
    port s (move p d) (opp d) n + incoming (move p d) (opp d) (run s n) +
      incoming p d s := by
  induction n with
  | zero => simp [port,Nat.add_comm]
  | succ n ih =>
    have he := incoming_step (move p d) (opp d) (run s n)
    rw [show move (move p d) (opp d) = p by
          cases d <;> simp [opp,move],
        show opp (opp d) = d by cases d <;> rfl] at he
    simp only [port,run_succ]
    rw [incoming_step,he]
    omega

theorem port_adjacent (s : State) (p : Point) (d : Direction) (n : Nat) :
    port s p d n ≤ port s (move p d) (opp d) n + 2 := by
  have hi : ∀ (q : Point) (b : Direction) (r : State), incoming q b r ≤ 1 := by
    intros; unfold incoming; split <;> omega
  have := port_balance s p d n
  have := hi (move p d) (opp d) (run s n)
  have := hi p d s
  omega

theorem port_axes (s : State) (p : Point) (n : Nat) :
    port s p .west n + port s p .east n = (visitTimes s p n).length ∧
    port s p .south n + port s p .north n = (visitTimes s p n).length := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have he : (visitTimes s p (k+1)).length = (visitTimes s p k).length +
        (if (run s k).pos = p then 1 else 0) := by
      by_cases hp : (run s k).pos = p <;> simp [visitTimes,List.range_succ,hp]
    rw [he]
    by_cases hp : (run s k).pos = p
    · cases hd : (run s k).dir <;> cases hc : (run s k).board p <;>
        simp [port,incoming,outgoing,hp,hd,hc,step,turn,opp,Direction.left,
          Direction.right] <;> omega
    · simpa [port,incoming,outgoing,hp] using ih

theorem color_charge (s : State) (p : Point) (n : Nat) :
    (colorTimes s p (!upperColor s p) n).length ≤
      port s p .east n + port s p .north n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    have he : (colorTimes s p (!upperColor s p) (k+1)).length =
        (colorTimes s p (!upperColor s p) k).length +
        (if (run s k).pos = p ∧ (run s k).board p = !upperColor s p then 1 else 0) := by
      by_cases hp : (run s k).pos = p <;>
        by_cases hc : (run s k).board p = !upperColor s p <;>
          simp [colorTimes,List.range_succ,hp,hc]
    rw [he,port,port]
    split
    · rename_i h
      obtain ⟨hp,hc⟩ := h
      have hu : upperColor s p = !(run s k).dir.horizontal := by
        have hax := axisParity_run s k
        unfold upperColor axisParity at hax ⊢
        rw [hp] at hax
        cases hd : (run s k).dir.horizontal
        · simp [hd] at hax ⊢
          exact hax
        · simp [hd] at hax ⊢
          omega
      have hcolor : (run s k).board p = (run s k).dir.horizontal := by
        rw [hc,hu,Bool.not_not]
      have hb : 1 ≤ incoming p .east (run s k) + outgoing p .east (run s k) +
          incoming p .north (run s k) + outgoing p .north (run s k) := by
        cases hd : (run s k).dir <;>
          simp [incoming,outgoing,hp,hcolor,hd,step,turn,opp,
            Direction.horizontal,Direction.right,Direction.left]
      omega
    · omega

/-- Horizontal propagation costs only an additive error. -/
theorem west_le_east (s : State) (p : Point) (n : Nat) :
    port s p .west n ≤ port s p .east n + 2 * port s p .north n + 1 := by
  have := (port_axes s p n).1
  have := color_charge s p n
  have := visits_le_twice_color_add_one s p (!upperColor s p) n
  omega

theorem row_step (s : State) (p : Point) (n : Nat) :
    port s p .west n ≤ port s (move p .east) .west n +
      2 * (visitTimes s (move p .north) n).length + 7 := by
  have := west_le_east s p n
  have he := port_adjacent s p .east n
  have hn := port_adjacent s p .north n
  have := (port_axes s (move p .north) n).2
  simp only [opp] at he hn
  omega

end LangtonsAnt.AxialCurrent

