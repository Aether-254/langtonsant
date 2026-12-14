import QuarterPrice

/-!
# Reachable examples

Ten changes after 32 moves illustrate a strict gain over the
site-residue bound even after rounding modulo sixteen. A separate
28-move window realizes the fourfold corner, both double strips
and a single isolated mark. A 41-move example exercises the extra
four-turn charge when both residue pairs are concentrated.
-/
namespace LangtonsAnt.ReadClock.Quadrant.Sample
open BoardTrace AxialCurrent DiagonalStrip

def marks : List Point :=
  [(-3,-2),(-3,-1),(-2,-3),(-2,-2),(-2,0),(-1,-3),(-1,1),(0,1),(1,-1),(1,0)]

def target (p : Point) : Bool := decide (p ∈ marks)

def tests : List Point := [(0,0),(0,-1),(-1,0),(-1,-1),(-2,-1),(-1,-2)] ++ marks

set_option maxHeartbeats 5000000 in
theorem decoded :
    marks.length = 10 ∧ lowerTime blank target marks tests = 16 ∧
    portDebt blank target marks tests = 32 ∧ portLower blank target marks tests = 32 := by
  decide +kernel

theorem requires (n : Nat) (h : (run blank n).board = target) : 32 ≤ n := by
  have hc : Covers blank.board (run blank n).board marks := by
    intro p hp
    rw [h] at hp
    simpa [blank,target] using hp
  have hd : marks.Nodup := by decide
  have ht : tests.Nodup := by decide
  have hh := (portLower_run blank n hd hc ht).2.1
  rwa [h,decoded.2.2.2] at hh

private theorem away (s : State) (p : Point) (n : Nat)
    (h : ∀ t < n, (run s t).pos ≠ p) : (run s n).board p = s.board p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change flip (run s n).board (run s n).pos p = _
    rw [flip_other _ (Ne.symm (h n (by omega)))]
    exact ih (fun t ht => h t (by omega))

set_option maxHeartbeats 4000000 in
theorem reached : (run blank 32).board = target := by
  have htest : ∀ p ∈ tests, (run blank 32).board p = target p := by decide +kernel
  have hpath : ∀ i ∈ List.range 32, (run blank i).pos ∈ tests := by decide +kernel
  funext p
  by_cases hp : p ∈ tests
  · exact htest p hp
  · have hh : p ∉ marks := fun h => hp (by simp [tests,h])
    rw [away blank p 32 (fun t ht he => hp (he ▸ hpath t (List.mem_range.mpr ht)))]
    simp [target,blank,hh]

def start : State :=
  ⟨fun p => decide (p ∈ ([(-2,-1),(-2,0),(-1,-2),(0,-2),(1,-1),(1,0)] : List Point)),
    (1,-1),.east⟩

def patch : List Point := [(0,0),(0,1),(1,0),(1,1)]

set_option maxHeartbeats 4000000 in
theorem one_change : ∀ p : Point,
    p = (1,1) ↔ NE (0,0) p ∧ start.board p ≠ (run start 28).board p := by
  have htest : ∀ p ∈ patch,
      (p = (1,1) ↔ NE (0,0) p ∧ start.board p ≠ (run start 28).board p) := by decide +kernel
  have hpath : ∀ i ∈ List.range 28,
      NE (0,0) (run start i).pos → (run start i).pos ∈ patch := by decide +kernel
  intro p
  by_cases hp : p ∈ patch
  · exact htest p hp
  · constructor
    · intro h;subst p;exact False.elim (hp (by decide))
    · rintro ⟨hh,hne⟩
      apply False.elim
      apply hne
      exact (away start p 28 fun t ht he => hp (he ▸ hpath t (List.mem_range.mpr ht)
        (by rw [he];exact hh))).symm

set_option maxHeartbeats 4000000 in
theorem tight_patch :
    ¬ NE (0,0) start.pos ∧ ¬ NE (0,0) (run start 28).pos ∧
    (patch.map (fun p => (visitTimes start p 28).length)) = [4,2,2,1] := by
  decide +kernel

def seven : State :=
  ⟨fun p => decide (p ∈ ([(-3,-1),(-3,0),(-2,-2),(-2,1),(-1,-2),
    (-1,-1),(-1,0),(-1,1),(2,-1),(2,0)] : List Point)),(0,0),.north⟩

set_option maxHeartbeats 5000000 in
theorem concentrated_case :
    let r := fun d => port seven (0,0) d 41 % 4
    (visitTimes seven (0,0) 41).length = 7 ∧ paired r = 3 ∧ price r = 7 := by
  decide +kernel

end LangtonsAnt.ReadClock.Quadrant.Sample
