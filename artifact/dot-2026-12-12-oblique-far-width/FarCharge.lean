import FarWindow

/-!
# Vertical-charge accounting

Each visit uses one vertical incidence. The two ends of a vertical
edge lie three layers apart, so twice the mass of any prefix is at
most P. Prefixes scanned from opposite walls can be paid together
when their vertical-edge sets do not overlap.
-/
namespace LangtonsAnt.RankPorts.Far.Window
variable {w : Word} (v : Window w)

def charge (s : Bool) (d : Nat) := (v.front s (d+3)).long.length

def cost (s : Bool) : Nat → Nat
  | 0 => 0
  | d+1 => cost s d + v.charge s d

theorem cost_step (s : Bool) (d : Nat) :
    v.cost s (d+1) = v.cost s d + v.charge s d := rfl

def height (s : Bool) (i : Nat) : Int :=
  if s then v.top - w.label i else w.label i - v.bot

def traffic (s : Bool) (d : Nat) :=
  (List.range w.P).countP fun i => decide (v.height s i < (d : Int))

theorem height_eq (s : Bool) (d i : Nat) :
    v.height s i = d ↔ w.label i = v.layerAt s d := by
  cases s <;> simp [height,layerAt] <;> omega

theorem height_bounds (s : Bool) {i : Nat} (hi : i < w.P) :
    0 ≤ v.height s i ∧ v.height s i ≤ (v.span : Int) := by
  have := v.bounds i hi
  have := v.span_cast
  cases s <;> simp [height] <;> omega

theorem traffic_zero (s : Bool) : v.traffic s 0 = 0 := by
  apply List.countP_eq_zero.mpr
  intro i hi
  have := v.height_bounds s (List.mem_range.mp hi)
  simp [show ¬v.height s i < 0 by omega]

theorem traffic_step (s : Bool) (d : Nat) :
    v.traffic s (d+1) = v.traffic s d + (v.strip s d).length := by
  rw [traffic, traffic, strip, Word.row, List.length_map, (w.ids_perm _).length_eq,
    ← List.countP_eq_length_filter]
  apply split_count
  intro i _
  simp only [decide_eq_true_eq, ← v.height_eq]
  split <;> split <;> split <;> omega

theorem charge_far (s : Bool) (d : Nat) :
    v.charge s d = (port false (horiz w.q d) (v.strip s d)).length := by
  rw [charge, ← v.front_one s (d+2), show d+2 = d+1+1 by omega]
  rw [v.front_step s (d+1),v.front_step s d]
  simp [Delay.transfer]

theorem charge_short (s : Bool) (d : Nat) :
    (v.front s (d+1)).short.length =
      (port false (!(horiz w.q d)) (v.strip s d)).length := by
  rw [front_step]
  simp [Delay.transfer]

theorem strip_long (s : Bool) (d : Nat) :
    (v.front s d).long.length + v.charge s d = (v.strip s d).length := by
  rw [charge_far]
  have hi := v.front_in s d
  have ho := v.front_out s d
  cases he : horiz w.q d
  · simp only [he,Delay.Buffer.outgoing,Bool.false_eq_true,↓reduceIte] at ho
    rw [ho]
    exact port_sum _ _
  · simp only [he,Delay.Buffer.incoming,↓reduceIte] at hi
    rw [hi]
    exact port_sum _ _

theorem strip_short (s : Bool) (d : Nat) :
    (v.front s d).short.length + (v.front s (d+1)).short.length = (v.strip s d).length := by
  rw [charge_short]
  have hi := v.front_in s d
  have ho := v.front_out s d
  cases he : horiz w.q d
  · simp only [he,Delay.Buffer.incoming,Bool.false_eq_true,↓reduceIte] at hi
    rw [hi]
    exact port_sum _ _
  · simp only [he,Delay.Buffer.outgoing,↓reduceIte] at ho
    rw [ho]
    exact port_sum _ _

theorem balance (s : Bool) (d : Nat) :
    (v.front s d).short.length + (v.front s d).one.length =
      (v.front s d).long.length + (v.front s d).two.length := by
  induction d with
  | zero => rw [front_zero]; rfl
  | succ d ih =>
    rw [front_one,front_two] at ih ⊢
    change (v.front s (d+1)).short.length + (v.front s (d+2)).long.length =
      (v.front s (d+1)).long.length + (v.front s (d+3)).long.length
    have hf := v.strip_long s d
    unfold charge at hf
    have hs := v.strip_short s d
    omega

theorem cost_mono (s : Bool) {i j : Nat} (h : i ≤ j) :
    v.cost s i ≤ v.cost s j := by
  induction j with
  | zero => rw [show i = 0 by omega]; exact Nat.le_refl _
  | succ j ih =>
    by_cases he : i = j+1
    · rw [he]; exact Nat.le_refl _
    have := ih (by omega)
    rw [v.cost_step s j]
    omega

theorem traffic_cost (s : Bool) (d : Nat) :
    v.traffic s (d+3) = v.cost s (d+3) + v.cost s d := by
  induction d with
  | zero =>
    have h₀ := v.strip_long s 0
    have h₁ := v.strip_long s 1
    have h₂ := v.strip_long s 2
    rw [← v.front_one s 0] at h₁
    rw [← v.front_two s 0] at h₂
    simp only [front_zero, Delay.empty, List.length_nil,Nat.zero_add] at h₀ h₁ h₂
    rw [traffic_step,traffic_step,traffic_step,traffic_zero]
    simp only [cost]
    omega
  | succ d ih =>
    rw [show d.succ+3 = d+3+1 by omega,traffic_step,ih,v.cost_step s (d+3),
      v.cost_step s d]
    have h := v.strip_long s (d+3)
    change v.charge s d + _ = _ at h
    omega

theorem cost_limit (s : Bool) (d : Nat) : 2 * v.cost s d ≤ w.P := by
  have h : v.traffic s (d+3) ≤ w.P := by
    unfold traffic
    exact Nat.le_trans List.countP_le_length (Nat.le_of_eq List.length_range)
  have := v.cost_mono s (show d ≤ d+3 by omega)
  rw [v.traffic_cost] at h
  omega

theorem charge_reverse (s : Bool) {d k : Nat} (he : d+k+3 = v.span) :
    v.charge s d = v.charge (!s) k := by
  rw [charge_far,← v.horizontal s,strip,w.opposite,charge,front,
    v.opposite_at s (by omega : d+(k+3) = v.span)]
  simp [Word.queue,Word.socket]

theorem cost_split (s : Bool) {d k : Nat} (he : d+k+2 = v.span) :
    v.cost s d + v.cost (!s) k = v.cost s (d+k) := by
  induction k generalizing d with
  | zero => simp [cost]
  | succ k ih =>
    have hx := ih (d := d+1) (by omega)
    rw [v.cost_step s d] at hx
    rw [v.cost_step (!s) k,← v.charge_reverse s (by omega : d+k+3 = v.span)]
    rw [show d+k.succ = d+1+k by omega]
    omega

theorem joint (s : Bool) {d k : Nat} (he : d+k+2 ≤ v.span) :
    2*(v.cost s d + v.cost (!s) k) ≤ w.P := by
  have hk : d+(v.span-(d+2))+2 = v.span := by omega
  have hx := v.cost_limit s (d+(v.span-(d+2)))
  rw [← v.cost_split s hk] at hx
  have := v.cost_mono (!s) (show k ≤ v.span-(d+2) by omega)
  omega

end LangtonsAnt.RankPorts.Far.Window
