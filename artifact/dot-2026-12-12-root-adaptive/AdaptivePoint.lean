import AdaptiveHit

/-!
# Pointwise bounds by the rank of a patch site

Cut away the two tails before and after hits of p. All remaining
queries are within floor(d/2) steps of a hit of the patch. Use the
less crowded of the two opposite strict diagonal half-planes.
-/

namespace LangtonsAnt.RangePower.Root.Adaptive
open Cone (count)
noncomputable section

variable {s : State} {n d r : Nat} {A : List Point} {p : Point}

def above (A : List Point) (p : Point) := count A (fun q => weight p<weight q)
def below (A : List Point) (p : Point) := count A (fun q => weight q<weight p)
def rank (A : List Point) (p : Point) := min (above A p) (below A p)
def height (d j : Nat) := j*d+d/2

theorem Meets.limit (h : Meets A s (n+1) d) (hs : s.pos=p) (he : (run s n).pos=p) :
    visits s (n+1) p ≤ Shift.price (height d (above A p)) := by
  apply Shift.diagonal
  intro i hi
  unfold height
  by_cases hl : i≤d/2
  · have ht := (Shift.lipschitz s 0 i (Nat.zero_le _)).1
    rw [run_zero,hs] at ht
    omega
  by_cases hr : n≤i+d/2
  · have ht := (Shift.lipschitz s i n (by omega)).2
    rw [he] at ht
    omega
  obtain ⟨j,h₁,h₂,hp⟩ := h (i-d/2) (by omega)
  have hu := h.reach (r:=above A p) (z:=weight p) (by rw [hs];omega) (by omega) hp
    (Nat.le_refl _)
  rcases Nat.le_total i j with hij|hij
  · have ht := (Shift.lipschitz s i j hij).2
    omega
  · have ht := (Shift.lipschitz s j i hij).1
    omega

theorem Meets.forward (h : Meets A s n d) (p : Point) :
    visits s n p ≤ Shift.price (height d (above A p)) := by
  induction n generalizing s with
  | zero => simp [visits,DiagonalStrip.visitTimes]
  | succ n ih =>
    by_cases hs : s.pos=p
    · by_cases he : (run s n).pos=p
      · exact h.limit hs he
      · rw [split,Shift.one_miss he,Nat.add_zero]
        exact ih (h.prefix (by omega))
    · rw [Nat.add_comm,split,Shift.one_miss hs,Nat.zero_add]
      exact ih (h.cut (by omega))

theorem Meets.backward (h : Meets A s n d) (p : Point) :
    visits s n p ≤ Shift.price (height d (below A p)) := by
  have hh : Meets (A.map (rotatePoint .south)) (rotateState .south s) n d := by
    intro i hi
    obtain ⟨j,h₁,h₂,hp⟩ := h i hi
    exact ⟨j,h₁,h₂,by rw [rotate_run];exact List.mem_map.mpr ⟨_,hp,rfl⟩⟩
  have hv : visits (rotateState .south s) n (rotatePoint .south p) = visits s n p := by
    unfold visits DiagonalStrip.visitTimes
    congr 2
    funext i
    rw [rotate_run]
    simp [rotateState,rotatePoint,Prod.ext_iff]
  have he : above (A.map (rotatePoint .south)) (rotatePoint .south p)=below A p := by
    rw [above,below,Cone.count_map]
    congr 1
    funext q
    simp [rotatePoint,weight]
    omega
  have ht := hh.forward (rotatePoint .south p)
  rwa [hv,he] at ht

theorem Meets.point (h : Meets A s n d) (p : Point) :
    visits s n p ≤ Shift.price (height d (rank A p)) := by
  rcases Nat.le_total (above A p) (below A p) with hl|hl
  · rw [rank,Nat.min_eq_left hl];exact h.forward p
  · rw [rank,Nat.min_eq_right hl];exact h.backward p

end
end LangtonsAnt.RangePower.Root.Adaptive
