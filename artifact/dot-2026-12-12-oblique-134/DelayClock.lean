import DelayRank
import RankedPacked

/-!
# Clock coordinates on the primitive oblique quotient

For drift (3,−σ), t=x+3σy labels a translation class. The time
i+σPy is constant under simultaneous translation by one period.
Subtracting 4t is a gauge choice: clocks on one layer retain their
order and their residues, and the signed edge delays stay in range.
-/
namespace LangtonsAnt.RankPorts.Delay

def vector (q : Bool) : Point := (3, if q then -1 else 1)

def alt (q : Bool) (p : Point) : Int := if q then p.2 else -p.2

def tilt (q : Bool) (p : Point) := p.1 + 3 * alt q p

theorem nz (q : Bool) : vector q ≠ (0,0) := by cases q <;> decide

theorem same_row (q : Bool) (p : Point) (t : Int) :
    Drift.SameClass (vector q) p (t,0) ↔ tilt q p = t := by
  constructor
  · rintro ⟨z,h⟩
    cases q <;> simp [vector, tilt, alt, addPoint, scalePoint] at h ⊢ <;> omega
  · intro h
    refine ⟨alt q p, ?_⟩
    cases q <;> simp [vector, tilt, alt, addPoint, scalePoint] at h ⊢ <;> omega

structure Word where
  P : Nat
  read : Nat → Bool
  q : Bool
  ok : ConsistentWord P read
  hd : wordDrift P read = vector q
  cap : P ≤ 138

namespace Word
variable (w : Word)

def label (i : Nat) := tilt w.q (wordPos w.read i)

def clock (i : Nat) : Int :=
  (i : Int) + (w.P : Int) * alt w.q (wordPos w.read i) - 4 * w.label i

def ids (t : Int) := ranked (vector w.q) w.P w.read (t,0)

theorem ids_iff {i : Nat} {t : Int} :
    i ∈ w.ids t ↔ i < w.P ∧ w.label i = t := by
  rw [ids, (ranked_perm w.hd (nz _) _).mem_iff, Drift.mem_classPhases, same_row]
  rfl

theorem ids_perm (t : Int) :
    (w.ids t).Perm ((List.range w.P).filter (fun i => decide (w.label i = t))) := by
  refine (ranked_perm w.hd (nz _) _).trans (List.Perm.of_eq ?_)
  unfold Drift.classPhases
  apply List.filter_congr
  intro i _
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq, same_row]
  rfl

theorem axis (i : Nat) : (inDir w.read i).horizontal = !(parity (w.label i)) := by
  rw [inDir_horizontal_eq]
  have hz : layer (wordPos w.read i) % 2 = w.label i % 2 := by
    cases hq : w.q <;> simp [label, tilt, alt, layer, weight, hq] <;> omega
  rw [hz]
  by_cases he : w.label i % 2 = 0
  · simp [parity, he]
  · simp [parity, show w.label i % 2 = 1 by omega]

theorem axis_out (i : Nat) : (outDir w.read i).horizontal = parity (w.label i) := by
  have hf : (outDir w.read i).horizontal = !(inDir w.read i).horizontal := by
    unfold outDir
    cases w.read i <;> cases inDir w.read i <;> rfl
  rw [hf, w.axis, Bool.not_not]

private theorem horizontal_clock (i : Nat) :
    (2 * (wordPos w.read i).1 -
      (if (inDir w.read i).horizontal then (1 : Int) else 0) - (i : Int)) % 4 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (2 * (move (wordPos w.read i) (turn (w.read i) (inDir w.read i))).1 -
      (if (turn (w.read i) (inDir w.read i)).horizontal then (1 : Int) else 0) -
      ((i+1 : Nat) : Int)) % 4 = 0
    cases hd : inDir w.read i <;> cases hc : w.read i <;>
      simp only [hd, turn, Bool.false_eq_true, ↓reduceIte, Direction.horizontal,
        Direction.left, Direction.right, move] at ih ⊢ <;> omega

theorem period : w.P % 4 = 2 := by
  have hx : (wordPos w.read w.P).1 = 3 := congrArg Prod.fst w.hd
  have hh : inDir w.read w.P = .north := w.ok.1
  have ha := w.horizontal_clock w.P
  rw [hx,hh] at ha
  simp [Direction.horizontal] at ha
  omega

theorem pos : 0 < w.P := by have := w.period; omega

theorem mod_clock (i : Nat) :
    (2 * w.label i - (if !(parity (w.label i)) then (1 : Int) else 0) - w.clock i) % 4 = 0 := by
  have hx := w.horizontal_clock i
  rw [w.axis] at hx
  have hp : (w.P : Int) % 4 = 2 := by have := w.period; omega
  have hm : ((w.P : Int) * alt w.q (wordPos w.read i)) % 4 =
      (2 * alt w.q (wordPos w.read i)) % 4 := by
    rw [Int.mul_emod, hp]
    conv => rhs; rw [Int.mul_emod]
    rfl
  unfold clock
  unfold label tilt at hx ⊢
  omega

theorem clock_eq {i : Nat} {t : Int} (ht : w.label i = t) :
    w.clock i = Drift.stableTime (vector w.q) w.P w.read i +
      (w.P : Int) * Drift.lift (vector w.q) (t,0) - 4*t := by
  have he : (t, (0 : Int)) = addPoint (wordPos w.read i)
      (scalePoint (vector w.q) (alt w.q (wordPos w.read i))) := by
    cases hq : w.q <;> simp [label, vector, tilt, alt, addPoint, scalePoint, hq] at ht ⊢ <;> omega
  have hs := Drift.lift_diff_of_eq_add_scale (nz _) he
  rw [clock, ht, ← hs, Int.mul_sub, Drift.stableTime]
  omega

theorem gap {i j : Nat} {t : Int} (hi : i ∈ w.ids t) (hj : j ∈ w.ids t)
    (hij : Drift.stableRank w.P w.read i < Drift.stableRank w.P w.read j) :
    w.clock i + 4 ≤ w.clock j := by
  obtain ⟨hi,ei⟩ := w.ids_iff.mp hi
  obtain ⟨hj,ej⟩ := w.ids_iff.mp hj
  have hc := ((same_row w.q _ _).mpr ei).trans ((same_row w.q _ _).mpr ej).symm
  have hlt := (Drift.stableRank_lt_iff_stableTime_lt w.hd (nz _) hi hj hc).mp hij
  have xi := w.mod_clock i
  have xj := w.mod_clock j
  rw [ei] at xi
  rw [ej] at xj
  have ci := w.clock_eq ei
  have cj := w.clock_eq ej
  omega

def hor (i : Nat) : Int := if (inDir w.read i).horizontal then 1 else 0

private theorem y_speed (m n : Nat) :
    let dy := (wordPos w.read (m+n)).2 - (wordPos w.read m).2
    2*dy ≤ (n : Int) + w.hor m - w.hor (m+n) ∧
    -2*dy ≤ (n : Int) + w.hor m - w.hor (m+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : wordPos w.read (m+n.succ) =
      move (wordPos w.read (m+n)) (turn (w.read (m+n)) (inDir w.read (m+n))) := rfl
    have hd : inDir w.read (m+n.succ) = turn (w.read (m+n)) (inDir w.read (m+n)) := rfl
    unfold hor at ih ⊢
    rw [hp,hd]
    cases hi : inDir w.read (m+n) <;> cases hc : w.read (m+n) <;>
      simp only [hi, turn, Direction.left, Direction.right, Direction.horizontal,
        move, Bool.false_eq_true, ↓reduceIte] at ih ⊢ <;> omega

theorem altitude {i : Nat} (hi : i < w.P) :
    -35 ≤ alt w.q (wordPos w.read i) ∧ alt w.q (wordPos w.read i) ≤ 35 := by
  have h₀ := w.y_speed 0 i
  have h₁ := w.y_speed i (w.P-i)
  have hh : w.hor 0 = 0 := rfl
  have hf : (wordPos w.read 0).2 = 0 := rfl
  have he : w.hor w.P = 0 := by
    have hn : inDir w.read w.P = .north := w.ok.1
    simp [hor,hn,Direction.horizontal]
  have ht : wordPos w.read w.P = vector w.q := w.hd
  simp only [Nat.zero_add,hh,hf] at h₀
  simp only [Nat.add_sub_of_le (Nat.le_of_lt hi),ht,he] at h₁
  have := w.cap
  cases hq : w.q <;> simp [hq, vector, alt] at h₁ ⊢ <;> omega

theorem clock_small {i : Nat} (hi : i < w.P) : Small (w.clock i) := by
  have hx := wordPos_bounds w.read i
  have hy := w.altitude hi
  have hl := Int.mul_le_mul_of_nonneg_left hy.1 (show 0 ≤ (w.P : Int) by omega)
  have hu := Int.mul_le_mul_of_nonneg_left hy.2 (show 0 ≤ (w.P : Int) by omega)
  have := w.cap
  unfold Small clock label tilt
  omega

end Word
end LangtonsAnt.RankPorts.Delay
