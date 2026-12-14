import VaultTwo
import VaultWall

/-!
# Paired lane events for a wall of an unbounded period

Only the selected wall prefix is clocked, using the compressed two-lane
clock. The full period P need not be at most the projector horizon.
-/
namespace LangtonsAnt.RankPorts.TwinWall
open TwoCellDiagonal
open Vault (Wall)
def heightAt (P : Nat) (r : Nat → Bool) (s : Bool) (i : Nat) :=
  if s then topLayer P r - layer (wordPos r i)
  else layer (wordPos r i) - botLayer P r

structure Word where
  P : Nat
  read : Nat → Bool
  ok : ConsistentWord P read
  drift : wordDrift P read = (2,-2)
  side : Bool
  depth : Nat
  cut : Nat
  cut_lt : cut < P
  high : depth ≤ heightAt P read side cut
  horizon : WideHorizon

namespace Word
variable (w : Word)

def span := (layerWidth w.P w.read).toNat

def layerAt (s : Bool) (d : Nat) : Int :=
  if s then topLayer w.P w.read - d else botLayer w.P w.read + d


def delta (s : Bool) (t : Int) : Int :=
  if s then topLayer w.P w.read - t else t - botLayer w.P w.read

def height (s : Bool) (i : Nat) := heightAt w.P w.read s i

def active (t : Int) : Prop := w.delta w.side t < w.depth

theorem pos : 0 < w.P := Nat.zero_lt_of_lt w.cut_lt

theorem period : w.P % 4 = 0 := period_mod_four_eq_zero w.ok w.drift

theorem span_cast : (w.span : Int) = topLayer w.P w.read - botLayer w.P w.read := by
  have := botLayer_le_topLayer (w := w.read) (P := w.P) w.pos
  unfold span layerWidth
  omega

theorem height_eq (s : Bool) (d i : Nat) :
    w.height s i = d ↔ layer (wordPos w.read i) = w.layerAt s d := by
  cases s <;> simp [height,heightAt, layerAt] <;> omega

theorem height_bounds (s : Bool) {i : Nat} (hi : i < w.P) :
    0 ≤ w.height s i ∧ w.height s i ≤ (w.span : Int) := by
  have := w.span_cast
  have ha := botLayer_le_layer (w := w.read) hi
  have hb := layer_le_topLayer (w := w.read) hi
  cases s <;> simp [height,heightAt] <;> omega

theorem height_step (s : Bool) (i : Nat) :
    w.height s (i+1) = w.height s i + (if beta w.read i != s then 1 else -1) := by
  cases s <;> cases hd : outDir w.read i <;>
    simp [height,heightAt,beta,layer_wordPos_succ,hd,layerDelta] <;> omega

theorem height_last (s : Bool) : w.height s w.P = w.height s 0 := by
  have hd : wordPos w.read w.P = (2,-2) := w.drift
  have hz : wordPos w.read 0 = (0,0) := rfl
  unfold height heightAt
  rw [hd,hz]
  rfl

theorem depth_le : w.depth ≤ w.span := by
  have := (w.height_bounds w.side w.cut_lt).2
  have hh : (w.depth : Int) ≤ w.height w.side w.cut := w.high
  omega

theorem zero_height (s : Bool) : ∃ i, i < w.P ∧ w.height s i = 0 := by
  cases s
  · obtain ⟨i,hi,he⟩ := exists_botLayer_phase (w:=w.read) w.pos
    exact ⟨i,hi,by simp [height,heightAt,he]⟩
  · obtain ⟨i,hi,he⟩ := exists_topLayer_phase (w:=w.read) w.pos
    exact ⟨i,hi,by simp [height,heightAt,he]⟩

def wall : Wall :=
  ⟨w.P,w.cut,w.cut_lt,w.height w.side,w.depth,w.high,
    fun i _ => by rw [w.height_step];split <;> omega,w.height_last _⟩

def window := w.wall.window

theorem live_iff {i : Nat} :
    i ∈ w.window.live ↔ i < w.P ∧ w.active (layer (wordPos w.read i)) := w.wall.mem

def balanced := w.window.twin w.horizon w.read

def Trimmed : Prop := w.window.Fits w.horizon.ticks ∧ w.window.live.length ≤ 76

theorem clock_small (ht : w.Trimmed) (i : Nat) :
    Small (w.balanced i) :=
  w.window.twin_small w.horizon w.read ht.1 ht.2 i

theorem live_of_class {t : Int} {b : Bool} {i : Nat}
    (ht : w.active t) (hi : i ∈ classPhases2 w.P w.read t b) : i ∈ w.window.live := by
  obtain ⟨hp,he,_⟩ := mem_classPhases2.mp hi
  exact w.live_iff.mpr ⟨hp,he.symm ▸ ht⟩

private theorem rank_spec {k : Nat} {t : Int} {r : Bool}
    (hk : k < classMult w.P w.read t r) :
    phaseOfRank w.P w.read t r k ∈ classPhases2 w.P w.read t r ∧
    Drift.stableRank w.P w.read (phaseOfRank w.P w.read t r k) = k := by
  obtain ⟨i, hi, he⟩ := Drift.stableRank_surjective_on_class
    (c := classRep t r) w.drift drift_two_negTwo_ne_zero hk
  let l := (classPhases2 w.P w.read t r).filter fun j =>
    decide (Drift.stableRank w.P w.read j = k)
  have h : i ∈ l := List.mem_filter.mpr ⟨hi, decide_eq_true he⟩
  have hh : l.headD 0 ∈ l := by
    cases hl : l with
    | nil => exact False.elim (List.ne_nil_of_mem h hl)
    | cons a tl => exact List.mem_cons_self
  obtain ⟨ha, hb⟩ := List.mem_filter.mp hh
  exact ⟨ha, of_decide_eq_true hb⟩

theorem mem_ranked {i : Nat} {t : Int} {r : Bool}
    (hi : i ∈ rankedClassPhases w.P w.read t r) :
    i ∈ classPhases2 w.P w.read t r := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi
  exact (w.rank_spec (List.mem_range.mp hk)).1

theorem ranked_perm (t : Int) (r : Bool) :
    (rankedClassPhases w.P w.read t r).Perm (classPhases2 w.P w.read t r) := by
  have h := (Drift.stableRank_map_perm_range (c := classRep t r)
    w.drift drift_two_negTwo_ne_zero).symm.map (phaseOfRank w.P w.read t r)
  rw [List.map_map] at h
  have he :
      (classPhases2 w.P w.read t r).map (phaseOfRank w.P w.read t r ∘
        Drift.stableRank w.P w.read) = classPhases2 w.P w.read t r := by
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro i hi
    have hk := Drift.stableRank_lt_class_length w.drift drift_two_negTwo_ne_zero hi
    obtain ⟨ha, hb⟩ := w.rank_spec (t := t) (r := r) hk
    exact Drift.stableRank_injective_on_class w.drift drift_two_negTwo_ne_zero ha hi hb
  exact h.trans (List.Perm.of_eq he)

def event (side : Bool) (i : Nat) : Event Int :=
  ⟨w.balanced i, alpha w.read i == side, beta w.read i == side⟩

def row (side : Bool) (t : Int) : Row Int :=
  fun r => (rankedClassPhases w.P w.read t r).map (w.event side)

private theorem exits {t : Int} {r : Bool} {i : Nat} (s : Bool)
    (hi : i ∈ classPhases2 w.P w.read t r) :
    (w.event s i).exits = ((w.event s i).enters ^^
      (parity t ^^ decide (Drift.stableRank w.P w.read i % 2 = 1))) := by
  rw [← Drift.consistentWord_stableRank_color w.ok (mem_classPhases2.mp hi).1]
  have eq (d : Direction) (b : Bool) :
      (decide (turn b d = .north ∨ turn b d = .east) == s) =
      ((decide (d = .south ∨ d = .west) == s) ^^ ((!d.horizontal) ^^ b)) := by
    cases d <;> cases b <;> cases s <;> rfl
  have hp : parity t = !(inDir w.read i).horizontal := by
    rw [inDir_horizontal_eq, (mem_classPhases2.mp hi).2.1]
    by_cases h : t % 2 = 0
    · simp [parity, h]
    · simp [parity, show t % 2 = 1 by omega]
  rw [hp]
  exact eq (inDir w.read i) (w.read i)

theorem legal (hw : w.Trimmed) (side : Bool) (t : Int) (ht : w.active t) : Legal (parity t) (w.row side t) := by
  intro r
  constructor
  · rw [alternating_iff]
    intro k hk
    simp only [row, rankedClassPhases, List.length_map, List.length_range] at hk
    obtain ⟨hi, he⟩ := w.rank_spec hk
    simp only [row, rankedClassPhases, List.getElem_map, List.getElem_range]
    simpa only [he] using w.exits side hi
  · rw [Gapped, row, rankedClassPhases, List.pairwise_map, List.pairwise_map,
      List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.getElem_range, List.getElem_range]
    rw [List.length_range] at hi hj
    obtain ⟨hi, ei⟩ := w.rank_spec hi
    obtain ⟨hj, ej⟩ := w.rank_spec hj
    exact w.window.twin_gap w.horizon w.read hw.1 w.ok w.drift
      (w.live_of_class ht hi) (w.live_of_class ht hj) hi hj (by rw [show w.window.period = w.P from rfl,ei,ej];exact hij)

end Word
end LangtonsAnt.RankPorts.TwinWall
