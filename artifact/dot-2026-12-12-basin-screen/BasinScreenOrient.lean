import BasinScreenPrice
import BasinTierWindows

/-!
# Project the stable black first visits onto a signed dominant axis

The same quarter-turn is used for the period vector and the positions
of the dark phase representatives. At tied magnitudes select x; at
zero displacement the projected cycle is empty.
-/
namespace LangtonsAnt.Basin.Screen
open Tier Spray Ripple.Fibre

def facing (v : Point) : Direction :=
  if v.2.natAbs≤v.1.natAbs then
    if 0≤v.1 then .north else .south
  else if 0≤v.2 then .east else .west

def mask (s : State) (T P : Nat) (v : Point) :=
  if peak v=0 then [] else
    residues (rotateState (facing v) (run s T)) P (rotatePoint (facing v) v)

def q (s : State) (T P : Nat) (v : Point) := (mask s T P v).length

def f (s : State) (T P : Nat) (v : Point) := (fronts (peak v) (mask s T P v)).length

variable {s : State} {P T K C R : Nat} {v : Point} {x : Int}

theorem face (v : Point) : (rotatePoint (facing v) v).1=(peak v:Int) := by
  unfold facing peak
  split <;> split <;> simp only [rotatePoint] <;> omega

theorem mask_iff (hm : 0<peak v) : x∈mask s T P v ↔
    ∃ i∈dark P (readColor (run s T)),
      (rotatePoint (facing v) (run s (T+i)).pos).1%(peak v:Int)=x := by
  rw [mask,ite_eq_right (by omega : peak v≠0),residue_iff,face,
    show readColor (rotateState (facing v) (run s T))=readColor (run s T) from
      funext (rotate_readColor _ _)]
  simp only [rotate_run,run_add]
  rfl

theorem mask_normal (s : State) (T P : Nat) (v : Point) :
    Normal (peak v) (mask s T P v) := by
  by_cases h : peak v=0
  · simp [mask,h,Normal]
  have hh := normal (rotateState (facing v) (run s T)) P (v:=rotatePoint (facing v) v)
    (by rw [face];omega)
  rw [face] at hh
  rw [mask,ite_eq_right h]
  exact hh

theorem mask_distinct (s : State) (T P : Nat) (v : Point) : (mask s T P v).Nodup := by
  unfold mask
  split
  · exact List.nodup_nil
  · exact Wing.unique_nodup _

theorem q_le (s : State) (T P : Nat) (v : Point) : q s T P v≤peak v := by
  by_cases h : peak v=0
  · simp [q,mask,h]
  have hn := mask_normal s T P v
  have hu := mask_distinct s T P v
  unfold q
  rw [←shadow_one hn hu]
  simpa using cap (by omega : 0<(peak v:Int)) (mask s T P v) 1

theorem f_le (s : State) (T P : Nat) (v : Point) : f s T P v≤q s T P v := fronts_le _ _

theorem q_dark (s : State) (T P : Nat) (v : Point) :
    q s T P v≤(dark P (readColor (run s T))).length := by
  unfold q mask
  split
  · exact Nat.zero_le _
  have hh := residue_le (rotateState (facing v) (run s T)) P (rotatePoint (facing v) v)
  rw [show readColor (rotateState (facing v) (run s T))=readColor (run s T) from
    funext (rotate_readColor _ _)] at hh
  exact hh

theorem q_gain (h : HighwayFrom s T P v) (hp : 0<P) (hc : Grows (initiallyBlack s) P C) :
    q s T P v≤C := by
  have hh := q_dark s T P v
  rw [Tier.identify h hp hc] at hh
  exact hh

theorem stronger (h : HighwayFrom s T P v) (hp : 0<P)
    (hc : Grows (initiallyBlack s) P C) (R : Nat) :
    price (peak v) (q s T P v) (f s T P v) R≤Tier.weight (peak v) R*C :=
  classes (q_le _ _ _ _) (f_le _ _ _ _) (q_gain h hp hc)

end LangtonsAnt.Basin.Screen
