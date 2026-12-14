import PowerPack
import TimeSites
import AxialRectangle
import StripMark

/-!
# Visit counts provide the offshoots

The north-west direction is obtained by reflecting the board and
complementing it. All time windows and all initial boards are allowed.
-/

namespace LangtonsAnt.RangePower
open Mouth.Pocket.Ten (trace rangeSize unit_step)
open Mouth.Pocket.Ten.Track (UnitMove seen seen_mem seen_nodup)
open DiagonalStrip (visitTimes)
open AxialCurrent (HotPath hot_path_of_many_visits)

noncomputable section

def sites (s : State) (n : Nat) := seen (trace s) n

def visits (s : State) (n : Nat) (p : Point) := (visitTimes s p n).length

variable {s : State} {n W : Nat} {p : Point}

theorem mem_sites (hv : 0 < visits s n p) : p ∈ sites s n := by
  apply Classical.byContradiction
  intro hm
  have he : Mouth.tally (fun q => q=p) s n = 0 := Picket.Time.empty
    (fun i hi h => hm (seen_mem.mpr ⟨i,hi,h⟩))
  rw [← Mouth.visits_eq] at he
  exact Nat.ne_of_gt hv he

theorem total_visits {V : Nat} (hv : ∀ p, visits s n p ≤ V) : n ≤ rangeSize s n * V := by
  have hi := Picket.Time.bound_points (F:=fun _ => True)
    (Picket.Time.seen_cover s n) (V:=V) (fun p _ => by rw [← Mouth.visits_eq]; exact hv p)
  have he : Mouth.tally (fun _ => True) s n = n := by
    clear hi hv
    induction n with
    | zero => rfl
    | succ n ih => rw [Mouth.tally_end,ih,ite_eq_left trivial]
  rw [he] at hi
  exact hi

private def offset (s : State) (p : Point) := (weight p - weight s.pos).natAbs

private theorem offset_iv (s : State) (i d : Nat) (hd : d ≤ offset s (trace s i)) :
    ∃ j, j ≤ i ∧ offset s (trace s j)=d := by
  induction i with
  | zero =>
    have he : offset s (trace s 0)=0 := by simp [offset,trace]
    exact ⟨0,Nat.le_refl _,by omega⟩
  | succ i ih =>
    by_cases he : d ≤ offset s (trace s i)
    · obtain ⟨j,hj,hv⟩ := ih he
      exact ⟨j,by omega,hv⟩
    have hm := unit_step s i
    refine ⟨i+1,Nat.le_refl _,?_⟩
    unfold UnitMove at hm
    unfold offset weight at hd he ⊢
    omega

theorem extent (hp : p ∈ sites s n) :
    weight s.pos - (rangeSize s n : Int) ≤ weight p ∧
    weight p ≤ weight s.pos + (rangeSize s n : Int) := by
  obtain ⟨i,hi,rfl⟩ := seen_mem.mp hp
  have hs : List.range (offset s (trace s i)+1) ⊆ (sites s n).map (offset s) := by
    intro d hd
    obtain ⟨j,hj,he⟩ := offset_iv s i d (Nat.le_of_lt_succ (List.mem_range.mp hd))
    exact List.mem_map.mpr ⟨_,seen_mem.mpr ⟨j,by omega,rfl⟩,he⟩
  have hl := List.nodup_range.length_le_of_subset hs
  rw [List.length_range,List.length_map] at hl
  unfold sites offset at hl
  unfold rangeSize
  omega

theorem extent_pair : ∀ a ∈ sites s n, ∀ b ∈ sites s n,
    weight b - weight a ≤ (2*(sites s n).length : Nat) := by
  intro a ha b hb
  have h₁ := (extent ha).1
  have h₂ := (extent hb).2
  unfold rangeSize at h₁ h₂
  unfold sites
  omega

def mirror (s : State) := StripRow.view false false s
def reflect (p : Point) : Point := (-p.1,p.2)

theorem mirror_visits (s : State) (n : Nat) (p : Point) :
    visits (mirror s) n (reflect p) = visits s n p := by
  unfold visits visitTimes mirror
  congr 2
  funext i
  rw [StripRow.view_run]
  simp [StripRow.view,StripRow.point,StripRow.signed,reflect,Prod.ext_iff]

private theorem reflect_mem (h : 0 < (visitTimes (mirror s) p n).length) :
    reflect p ∈ sites s n := by
  apply mem_sites
  rw [← mirror_visits,show reflect (reflect p) = p by simp [reflect]]
  exact h

private theorem reflect_path (h : HotPath (mirror s) n 0 p W) :
    Offshoot (sites s n) (reflect p) W := by
  induction h with
  | here hv => exact .here (reflect_mem hv)
  | east hv _ ih | north hv _ ih =>
    exact .next (reflect_mem hv) (by simp [NW,move,reflect] <;> omega) ih

theorem offshoot_of_visits (h : 8*3^W < visits s n p) : Offshoot (sites s n) p W := by
  have hh := mirror_visits s n p
  have hp : HotPath (mirror s) n 0 (reflect p) W :=
    hot_path_of_many_visits (by unfold visits at h hh;omega)
  simpa [reflect] using reflect_path hp

/-- Swap the two coordinates, again complementing colors. -/
def swap (s : State) := rotateState .east (mirror s)

theorem swap_visits (s : State) (n : Nat) (x y : Int) :
    visits (swap s) n (y,x) = visits s n (x,y) := by
  unfold visits visitTimes swap mirror
  congr 2
  funext i
  rw [rotate_run,StripRow.view_run]
  simp [rotateState,rotatePoint,StripRow.view,StripRow.point,StripRow.signed,Prod.ext_iff,And.comm]

end
end LangtonsAnt.RangePower
