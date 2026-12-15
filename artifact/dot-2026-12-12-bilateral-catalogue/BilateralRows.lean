import BilateralRoster
import BilateralStreak

/-!
# Catalogue annotations and extremal simultaneous intervals

The catalogue stores all compatible start indices, not just one
per interval. For each it records the exact number of further common
steps and both minimum initial budgets. We check the step column here;
the budgets are checked separately.
-/
namespace LangtonsAnt.Bilateral.Plate
open Onset Onset.Cost

structure Row where
  key : Nat
  last : Nat
  mass : Nat
  radius : Nat
  deriving DecidableEq

def Row.i (a : Row) := a.key/104
def Row.j (a : Row) := a.key%104

def rows : List Row :=
  [
    ⟨68,1,32,6⟩,⟨74,0,31,6⟩,⟨77,0,29,6⟩,⟨103,1,28,6⟩,
    ⟨106,1,29,6⟩,⟨171,0,31,6⟩,⟨181,1,30,6⟩,⟨184,1,28,6⟩,
    ⟨186,4,25,6⟩,⟨206,0,27,6⟩,⟨209,0,28,6⟩,⟨284,0,29,6⟩,
    ⟨286,3,28,7⟩,⟨287,0,27,7⟩,⟨289,3,24,6⟩,⟨389,2,29,6⟩,
    ⟨392,2,25,6⟩,⟨492,1,28,6⟩,⟨495,1,24,7⟩,⟨595,0,29,5⟩,
    ⟨598,0,25,7⟩,⟨807,0,28,7⟩,⟨5172,27,30,7⟩,⟨5175,3,32,7⟩,
    ⟨5275,26,31,6⟩,⟨5278,2,33,7⟩,⟨5378,25,32,6⟩,⟨5381,1,34,6⟩,
    ⟨5481,24,31,5⟩,⟨5484,0,33,6⟩,⟨5584,23,32,5⟩,⟨5687,22,31,4⟩,
    ⟨5790,21,30,4⟩,⟨5893,20,31,5⟩,⟨5996,19,32,5⟩,⟨6099,18,31,6⟩,
    ⟨6202,17,30,6⟩,⟨6305,16,29,5⟩,⟨6408,15,28,5⟩,⟨6511,14,29,4⟩,
    ⟨6614,13,30,4⟩,⟨6717,12,29,5⟩,⟨6820,11,28,5⟩,⟨6923,10,29,6⟩,
    ⟨6969,3,30,6⟩,⟨7026,9,30,6⟩,⟨7044,2,33,6⟩,⟨7047,2,31,7⟩,
    ⟨7049,0,30,6⟩,⟨7072,2,31,6⟩,⟨7129,8,31,5⟩,⟨7145,5,29,5⟩,
    ⟨7147,1,34,5⟩,⟨7148,0,31,6⟩,⟨7150,1,32,7⟩,⟨7232,7,32,5⟩,
    ⟨7248,4,30,5⟩,⟨7250,0,35,5⟩,⟨7253,0,33,6⟩,⟨7279,1,32,5⟩,
    ⟨7335,6,31,4⟩,⟨7351,3,29,4⟩,⟨7357,7,30,6⟩,⟨7360,4,30,6⟩,
    ⟨7362,1,29,5⟩,⟨7382,0,31,5⟩,⟨7438,5,30,4⟩,⟨7454,2,28,4⟩,
    ⟨7460,6,29,6⟩,⟨7463,3,29,7⟩,⟨7465,0,28,6⟩,⟨7541,4,31,5⟩,
    ⟨7557,1,29,5⟩,⟨7563,5,30,5⟩,⟨7566,2,30,7⟩,⟨7644,3,32,5⟩,
    ⟨7660,0,30,5⟩,⟨7666,4,31,5⟩,⟨7669,1,31,6⟩,⟨7696,2,30,6⟩,
    ⟨7747,2,31,6⟩,⟨7765,2,34,5⟩,⟨7769,3,30,5⟩,⟨7771,1,33,5⟩,
    ⟨7772,0,30,6⟩,⟨7774,1,31,7⟩,⟨7805,3,30,5⟩,⟨7850,1,32,6⟩,
    ⟨7868,1,35,5⟩,⟨7872,2,31,5⟩,⟨7874,0,34,5⟩,⟨7877,0,32,6⟩,
    ⟨7903,1,31,5⟩,⟨7906,1,30,6⟩,⟨7908,2,29,6⟩,⟨7953,0,31,7⟩,
    ⟨7956,3,34,6⟩,⟨7971,0,34,6⟩,⟨7972,0,32,6⟩,⟨7975,1,30,6⟩,
    ⟨7978,4,31,6⟩,⟨7981,1,31,6⟩,⟨7984,1,29,6⟩,⟨7986,2,28,6⟩,
    ⟨8006,0,30,6⟩,⟨8008,2,28,6⟩,⟨8009,0,29,6⟩,⟨8011,1,28,6⟩,
    ⟨8059,2,33,6⟩,⟨8077,2,32,6⟩,⟨8078,0,29,6⟩,⟨8081,3,30,6⟩,
    ⟨8083,1,31,6⟩,⟨8084,0,30,6⟩,⟨8086,1,29,7⟩,⟨8087,0,28,7⟩,
    ⟨8089,1,27,6⟩,⟨8114,0,29,7⟩,⟨8117,4,26,7⟩,⟨8162,1,34,7⟩,
    ⟨8180,1,33,7⟩,⟨8184,2,31,7⟩,⟨8186,0,32,7⟩,⟨8189,0,30,7⟩,
    ⟨8192,0,28,7⟩,⟨8215,1,29,7⟩,⟨8218,1,28,7⟩,⟨8220,3,25,7⟩,
    ⟨8223,0,29,7⟩,⟨8265,0,33,7⟩,⟨8283,0,32,7⟩,⟨8287,1,30,7⟩,
    ⟨8293,1,29,7⟩,⟨8296,1,27,7⟩,⟨8298,3,26,7⟩,⟨8313,0,28,7⟩,
    ⟨8318,0,28,7⟩,⟨8321,0,27,6⟩,⟨8323,2,24,6⟩,⟨8390,0,29,6⟩,
    ⟨8396,0,28,6⟩,⟨8398,2,27,7⟩,⟨8399,0,26,7⟩,⟨8401,2,25,6⟩,
    ⟨8403,3,24,6⟩,⟨8426,1,25,6⟩,⟨8491,0,31,6⟩,⟨8495,1,29,6⟩,
    ⟨8501,1,28,6⟩,⟨8504,1,26,6⟩,⟨8506,2,25,6⟩,⟨8526,0,27,6⟩,
    ⟨8529,0,24,6⟩,⟨8598,0,28,5⟩,⟨8604,0,27,6⟩,⟨8607,0,25,7⟩,
    ⟨8609,1,24,6⟩,⟨8712,0,25,6⟩,⟨10167,0,27,7⟩,⟨10609,3,26,6⟩,
    ⟨10678,3,30,5⟩,⟨10684,2,29,6⟩,⟨10687,2,27,7⟩,⟨10689,0,26,6⟩,
    ⟨10712,2,27,6⟩,⟨10781,2,31,5⟩,⟨10787,1,30,5⟩,⟨10790,1,28,7⟩]

theorem row_codes : rows.map Row.key=roster := by rfl

theorem size_rows : rows.length=168 ∧ (rows.map Row.key).Nodup := by
  have h := size.1
  rw [← row_codes,List.length_map] at h
  exact ⟨h,by rw [row_codes];exact size.2.1⟩

def starts := rows.filter fun a => decide (¬ Streak a.j a.i 1)

def lengths : List Nat := [1,2,3,4,5,6,8,28]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem steps : (∀ a ∈ rows, Stop a.i a.j a.last) ∧
    starts.length=51 ∧ (∀ a ∈ starts, a.last+1 ∈ lengths) ∧
    (∀ l ∈ lengths, ∃ a ∈ starts, a.last+1=l) := by
  decide +kernel

def Row.forward (a : Row) := wind a.i .north
def Row.backward (a : Row) := wind a.j (incoming a.i)

def Row.bend (a : Row) (d : Direction) := a.backward=rotatePoint d a.forward

instance (a : Row) (d : Direction) : Decidable (a.bend d) := by unfold Row.bend;infer_instance

def group (l : List Row) (d : Direction) := l.filter fun a => decide (a.bend d)

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem counts :
    (group rows .south).length=92 ∧ (group rows .west).length=38 ∧
    (group rows .east).length=38 ∧ (group starts .south).length=21 ∧
    (group starts .west).length=15 ∧ (group starts .east).length=15 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem directions :
    (∀ a ∈ rows, a.forward≠a.backward ∧
      (a.bend .south ∨ (a.bend .west ∨ a.bend .east) ∧ a.last≤4)) ∧
    (∃ a ∈ rows, a.last=27 ∧ a.bend .south) ∧
    (∃ a ∈ rows, a.last=4 ∧ a.bend .west) ∧
    (∃ a ∈ rows, a.last=4 ∧ a.bend .east) := by
  decide +kernel

variable {a : Row}

theorem inside (ha : a ∈ rows) : a.i<104 ∧ a.j<104 := by
  have hm : a.key ∈ roster := by rw [← row_codes];exact List.mem_map.mpr ⟨a,ha,rfl⟩
  have := size.2.2 _ hm
  unfold Row.i Row.j
  omega

theorem row_of {i j : Nat} (hj : j<104) (h : 104*i+j ∈ roster) :
    ∃ a ∈ rows, a.i=i ∧ a.j=j := by
  rw [← row_codes] at h
  obtain ⟨a,ha,he⟩ := List.mem_map.mp h
  refine ⟨a,ha,?_⟩
  unfold Row.i Row.j
  omega

theorem start_iff (a : Row) : a ∈ starts ↔ a ∈ rows ∧ ¬Streak a.j a.i 1 := by
  rw [starts,List.mem_filter,decide_eq_true_iff]

end LangtonsAnt.Bilateral.Plate
