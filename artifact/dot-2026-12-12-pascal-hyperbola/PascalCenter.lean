import PascalWalk

/-!
# A hot point facing away from any chosen center

The center need not be visited. Displacements in the chosen quadrant
increase both absolute offsets, so the product can be measured from
that center rather than from the root.
-/

namespace LangtonsAnt.RangePower.Pascal
open Patch (Guard)
open Mouth.Pocket.Ten (rangeSize trace)
open Mouth.Pocket.Ten.Track (seen_mem seen_nodup)
noncomputable section

def dx (c p : Point) := (p.1-c.1).natAbs
def dy (c p : Point) := (p.2-c.2).natAbs
def spread (c p : Point) := (dx c p+1)*(dy c p+1)

variable {A : List Point} {p c : Point} {s : State} {n K R : Nat}

theorem away (c p : Point) (x y : Nat) :
    (x+1)*(y+1) ≤ spread c (arrive (decide (c.1≤p.1)) (decide (c.2≤p.2)) p x y) := by
  apply Nat.mul_le_mul
  · by_cases h : c.1≤p.1 <;> simp [dx,arrive,h] <;> omega
  · by_cases h : c.2≤p.2 <;> simp [dy,arrive,h] <;> omega

theorem anchor (g : Guard s n A K) (hp : p∈A) (c : Point) :
    ∃ q∈A, ∃ e, 2*visits s n p ≤ 2^e*(2*K+1)+2 ∧ e^2 ≤ 25*spread c q := by
  by_cases he : visits s n p≤1
  · exact ⟨p,hp,0,by omega,by simp⟩
  let a := decide (c.1≤p.1)
  let b := decide (c.2≤p.2)
  obtain ⟨t,ht,hv⟩ := signed g p a b
  have hh : 2*visits s n p-3+2 < 2*visits t n (orient a b p) := by omega
  obtain ⟨d,f,h,hu⟩ := route ht (List.mem_map.mpr ⟨_,hp,rfl⟩) hh
  obtain ⟨e,he',hr⟩ := entropy (d+1) (f+1) (by omega) (by omega)
  have hc := Nat.lt_of_lt_of_le hu (Nat.mul_le_mul_right (2*K+1) he')
  exact ⟨arrive a b p d f,Walk.arrival h,e,by omega,
    Nat.le_trans hr (Nat.mul_le_mul_left _ (away c p d f))⟩

theorem peak (s : State) (hn : 0<n) :
    ∃ p∈sites s n, n ≤ rangeSize s n * visits s n p := by
  have ht : 0 < rangeSize s n := by
    have hm : trace s 0∈sites s n := seen_mem.mpr ⟨0,hn,rfl⟩
    exact List.length_pos_of_mem hm
  apply Classical.byContradiction
  intro h
  have hh (p : Point) : visits s n p ≤ (n-1)/rangeSize s n := by
    by_cases hp : 0<visits s n p
    · have ha : ¬n≤rangeSize s n * visits s n p := fun hu => h ⟨p,mem_sites hp,hu⟩
      rw [Nat.mul_comm] at ha
      exact (Nat.le_div_iff_mul_le ht).mpr (by omega)
    · exact Nat.le_trans (Nat.le_of_not_gt hp) (Nat.zero_le _)
  have hu := Nat.le_trans (total_visits hh) (Nat.mul_div_le (n-1) (rangeSize s n))
  omega

theorem pivot (s : State) (hn : 0<n) (c : Point) :
    ∃ q∈sites s n, ∃ e, n ≤ rangeSize s n * 2^e ∧ e^2 ≤ 25*spread c q := by
  obtain ⟨p,hp,hv⟩ := peak s hn
  have g : Guard s n (sites s n) 0 :=
    fun _ h => Nat.le_of_not_gt (fun hu => h.1 (mem_sites hu))
  obtain ⟨q,hq,e,he,hr⟩ := anchor g hp c
  rw [Nat.mul_zero,Nat.zero_add,Nat.mul_one] at he
  have := Nat.pow_pos (n:=e) (by decide : 0<2)
  exact ⟨q,hq,e,Nat.le_trans hv (Nat.mul_le_mul_left _ (by omega)),hr⟩

def box (c : Point) (R : Nat) :=
  (List.range (2*R)).flatMap (fun i : Nat =>
    (List.range (2*R)).map (fun j : Nat => (c.1-R+i,c.2-R+j)))

theorem box_length (c : Point) (R : Nat) : (box c R).length = 2*R*(2*R) := by
  have hh (xs : List Nat) :
      (xs.flatMap (fun i : Nat =>
        (List.range (2*R)).map (fun j : Nat => (c.1-R+i,c.2-R+j)))).length = xs.length*(2*R) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,
        List.length_cons,Nat.succ_mul xs.length,Nat.add_comm]
  rw [box,hh,List.length_range]

theorem box_mem (h : spread c p ≤ R) : p∈box c R := by
  have hx := Nat.le_trans (Nat.le_mul_of_pos_right (dx c p+1)
    (Nat.succ_pos (dy c p))) h
  have hy := Nat.le_trans (Nat.le_mul_of_pos_left (dy c p+1)
    (Nat.succ_pos (dx c p))) h
  unfold dx at hx
  unfold dy at hy
  unfold box
  refine List.mem_flatMap.mpr ⟨(p.1-c.1+R).toNat,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨(p.2-c.2+R).toNat,List.mem_range.mpr (by omega),?_⟩⟩
  apply Prod.ext <;> dsimp only <;> omega

theorem box_bound (h : ∀ p∈sites s n, spread c p≤R) : rangeSize s n ≤ 2*R*(2*R) := by
  have ht : sites s n ⊆ box c R := fun _ hp => box_mem (h _ hp)
  rw [←box_length c]
  exact (seen_nodup _ _).length_le_of_subset ht

end
end LangtonsAnt.RangePower.Pascal
