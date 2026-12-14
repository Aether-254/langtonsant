import ReturnShore
import AxialCurrent

/-!
# A quantitative current law with no exposure hypothesis

A local turn contributes a signed horizontal incidence. Subtract
the checker-adjusted color change: what remains is zero unless the
turn used the north port, and then has absolute value two.
-/
namespace LangtonsAnt.Returns
open AxialCurrent DiagonalStrip

def ink (s : State) (p : Point) : Int :=
  if axisParity s = weight p % 2 then bit (s.board p) else 1 - bit (s.board p)

def debt (s : State) (p : Point) (n : Nat) : Int :=
  port s p .east n - (port s p .west n : Int) - (ink (run s n) p - ink s p)

private theorem one_turn (s : State) (p : Point) :
    let e : Int := incoming p .east s + (outgoing p .east s : Int)
    let w : Int := incoming p .west s + (outgoing p .west s : Int)
    let d := e - w - (ink (step s) p - ink s p)
    let c : Int := 2 * ((incoming p .north s : Int) + outgoing p .north s)
    (-c ≤ d ∧ d ≤ c) := by
  by_cases h : s.pos = p
  · subst p
    have he : (step s).board s.pos = !(s.board s.pos) := flip_same _ _
    simp only [ink,axisParity_step,axis_here,he]
    cases hd : s.dir <;> cases hm : s.board s.pos <;>
      simp [bit,incoming,outgoing,opp,step,hd,hm,turn,Direction.horizontal,
        Direction.left,Direction.right]
  · have he : (step s).board p = s.board p := flip_other _ (Ne.symm h)
    simp [ink,axisParity_step,he,incoming,outgoing,h]

theorem debt_bound (s : State) (p : Point) (n : Nat) :
    -2 * (port s p .north n : Int) ≤ debt s p n ∧
    debt s p n ≤ 2 * (port s p .north n : Int) := by
  induction n with
  | zero => simp [debt,port]
  | succ n ih =>
    have h := one_turn (run s n) p
    dsimp only [debt] at ih h ⊢
    simp only [run_succ,port]
    omega

private theorem pulse_split (s : State) (x y : Int) :
    pulse s x y = outgoing (x,y) .east s + outgoing (x+1,y) .west s := by
  have hp : (step s).pos = move s.pos (step s).dir := rfl
  cases hd : (step s).dir <;> simp [pulse,Traverses,outgoing,hp,hd,move,Prod.ext_iff]
  all_goals first | omega | (split <;> omega) | (split <;> split <;> omega)

theorem traffic_ports (s : State) (x y : Int) (n : Nat) :
    traffic s x y 0 n + incoming (x,y) .east s =
      port s (x,y) .east n + incoming (x,y) .east (run s n) ∧
    traffic s x y 0 n + incoming (x+1,y) .west s =
      port s (x+1,y) .west n + incoming (x+1,y) .west (run s n) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have h₁ := incoming_step (x+1,y) .west (run s n)
    have h₂ := incoming_step (x,y) .east (run s n)
    simp [move,opp] at h₁ h₂
    simp only [traffic,Nat.zero_add,pulse_split,port,run_succ];omega

def tick (s : State) (p : Point) := if s.pos = p then 1 else 0
def changed (s t : State) (p : Point) := if s.board p = t.board p then 0 else 1

private theorem north_visits (s : State) (p : Point) (n : Nat) :
    port s p .north n ≤ (visitTimes s (move p .north) (n+1)).length +
      incoming p .north s := by
  have h₀ := port_balance s p .north n
  simp only [opp] at h₀
  have h₁ := (port_axes s (move p .north) n).2
  have h₂ : (visitTimes s (move p .north) (n+1)).length =
      (visitTimes s (move p .north) n).length + tick (run s n) (move p .north) := by
    by_cases h : (run s n).pos = move p .north <;>
      simp [visitTimes,List.range_succ,tick,h]
  have h₃ : incoming (move p .north) .south (run s n) ≤ tick (run s n) (move p .north) := by
    by_cases h : (run s n).pos = move p .north <;> simp [incoming,tick,h]
    split <;> omega
  omega

private theorem pending (s : State) (p : Point) :
    incoming p .east s + incoming p .west s + 2 * incoming p .north s ≤ 2 * tick s p ∧
    incoming p .east s + incoming p .west s ≤ tick s p := by
  by_cases h : s.pos = p <;> cases d : s.dir <;> simp [incoming,tick,h,d,opp]

private theorem ink_changed (s : State) (p : Point) (n : Nat) :
    ink s p - ink (run s n) p ≤ (changed s (run s n) p : Int) ∧
    ink (run s n) p - ink s p ≤ (changed s (run s n) p : Int) := by
  by_cases h : axisParity s = weight p % 2 <;> cases a : s.board p <;>
    cases b : (run s n).board p <;> simp [ink,axisParity_run,h,a,b,bit,changed]

def leak (s : State) (p : Point) (n : Nat) : Nat :=
  changed s (run s n) p + 2 * (visitTimes s (move p .north) (n+1)).length +
    2 * tick s p + tick (run s n) p

theorem current_gap (s : State) (x y : Int) (n : Nat) :
    traffic s x y 0 n ≤ traffic s (x-1) y 0 n + leak s (x,y) n ∧
    traffic s (x-1) y 0 n ≤ traffic s x y 0 n + leak s (x,y) n := by
  have ha := (traffic_ports s x y n).1
  have hb := (traffic_ports s (x-1) y n).2
  rw [show x-1+1=x by omega] at hb
  have hc := debt_bound s (x,y) n
  unfold debt at hc
  have hd := north_visits s (x,y) n
  have he := (pending s (x,y)).1
  have hf := (pending (run s n) (x,y)).2
  have hg := ink_changed s (x,y) n
  unfold leak;omega

end LangtonsAnt.Returns
