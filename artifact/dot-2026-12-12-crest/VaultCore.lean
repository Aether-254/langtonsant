import VaultWall
import TriadTop

/-! # A local prefix of an unrestricted three-lane cyclic word -/
namespace LangtonsAnt.RankPorts.Vault
open Triad (Rail vector nz rail rail_eq same_cell)
open Delay (ranked)

def heightAt (P : Nat) (r : Nat → Bool) (s : Bool) (i : Nat) :=
  if s then topLayer P r - layer (wordPos r i)
  else layer (wordPos r i) - botLayer P r

structure Word where
  P : Nat
  read : Nat → Bool
  ok : ConsistentWord P read
  drift : wordDrift P read = vector
  side : Bool
  depth : Nat
  cut : Nat
  cut_lt : cut < P
  high : depth ≤ heightAt P read side cut
  anchor : Rail

namespace Word
variable (w : Word)

def span := (layerWidth w.P w.read).toNat

def layerAt (s : Bool) (d : Nat) : Int :=
  if s then topLayer w.P w.read - d else botLayer w.P w.read + d


def delta (s : Bool) (t : Int) : Int :=
  if s then topLayer w.P w.read - t else t - botLayer w.P w.read

def height (s : Bool) (i : Nat) := heightAt w.P w.read s i

def active (t : Int) : Prop := w.delta w.side t < w.depth

def ids (t : Int) (r : Rail) := ranked vector w.P w.read (Triad.cell w.anchor t r)

theorem ids_iff {i : Nat} {t : Int} {r : Rail} :
    i ∈ w.ids t r ↔ i < w.P ∧ layer (wordPos w.read i) = t ∧
      rail w.anchor (wordPos w.read i) = r := by
  rw [ids, (Delay.ranked_perm w.drift nz _).mem_iff, Drift.mem_classPhases, same_cell]

theorem pos : 0 < w.P := Nat.zero_lt_of_lt w.cut_lt

theorem zero : layer (wordDrift w.P w.read) = 0 := by rw [w.drift]; rfl

theorem horizontal_clock (i : Nat) :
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
  have hx : (wordPos w.read w.P).1 = 3 := congrArg Prod.fst w.drift
  have hh : inDir w.read w.P = .north := w.ok.1
  have ha := w.horizontal_clock w.P
  rw [hx,hh] at ha
  simp [Direction.horizontal] at ha
  omega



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
  have hd : wordPos w.read w.P = vector := w.drift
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

def lift (p : Point) := (p.1-w.anchor.val)/3

def axis (i : Nat) := w.lift (wordPos w.read i)

def gauge (i : Nat) := 12 * (layer (wordPos w.read i) - w.layerAt w.side 0)

def clock := w.window.clock 134 w.axis w.gauge

def Trimmed : Prop := w.depth ≤ 10 ∧ w.window.Fits 134 ∧ w.window.live.length ≤ 76

theorem clock_small (ht : w.Trimmed) {i : Nat} (hi : i ∈ w.window.live) :
    Small (w.clock i) := by
  apply w.window.small ht.2.1 (by decide) ht.2.2
  obtain ⟨hp,ha⟩ := w.live_iff.mp hi
  have hl := botLayer_le_layer (w:=w.read) hp
  have hu := layer_le_topLayer (w:=w.read) hp
  have hd := ht.1
  simp only [gauge,active,delta,layerAt] at ha ⊢
  cases hs : w.side <;> simp [hs] at ha ⊢ <;> omega

end Word
end LangtonsAnt.RankPorts.Vault
