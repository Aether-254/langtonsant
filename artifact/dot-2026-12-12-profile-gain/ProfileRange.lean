import ProfileApex

/-!
# Telescoping over all heights

The drop map charges a subset of distinct queried sites, even if the
same site was queried at many different times.
-/

namespace LangtonsAnt.RangePower.Profile
open Mouth.Pocket.Ten (rangeSize)
noncomputable section

def hit (A : List Point) (y x : Int) := if (x,y) ∈ A then 1 else 0
def row (A : List Point) (l : Int) (m : Nat) (y : Int) :=
  line l m (hit A y)

private theorem single (p l : Int) (m : Nat) :
    line l m (fun x => if x=p then 1 else 0) ≤ 1 := by
  by_cases h : l ≤ p ∧ p < l+m
  · rw [line_point _ h.1 h.2]
    rw [line_zero (by intro x hx he;rw [ite_eq_right (by omega : x≠p)])]
    rw [line_zero (by intro x hx he;rw [ite_eq_right (by omega : x≠p)])]
    simp
  · rw [line_zero (by intro x hx he;rw [ite_eq_right (by omega : x≠p)])];omega

theorem grid (A : List Point) (l y : Int) (m d : Nat) :
    line y d (row A l m) ≤ A.length := by
  induction A with
  | nil =>
    rw [line_zero (by
      intro z _ _;apply line_zero;intro x _ _;simp [hit])]
    omega
  | cons p A ih =>
    have hr (z : Int) : row (p::A) l m z ≤ row A l m z + (if z=p.2 then 1 else 0) := by
      unfold row hit
      by_cases hz : z=p.2
      · rw [ite_eq_left hz]
        apply Nat.le_trans _ (Nat.add_le_add_left (single p.1 l m) _)
        rw [← line_add]
        apply line_mono
        intro x _ _
        simp only [List.mem_cons,Prod.ext_iff,hz, and_true]
        by_cases he : x=p.1 <;> simp [he]
      · rw [ite_eq_right hz,Nat.add_zero]
        apply line_mono
        intro x _ _
        simp [List.mem_cons,Prod.ext_iff,hz]
    rw [List.length_cons]
    apply Nat.le_trans _ (Nat.add_le_add ih (single p.2 y d))
    rw [←line_add]
    exact line_mono (fun z _ _ => hr z)

private theorem row_cost (s : State) (n m H : Nat) (y l : Int) :
    line l m (drops (apex s n H y) (apex s n H (y+1))) ≤ row (sites s n) l m y := by
  apply line_mono
  intro x _ _
  unfold drops hit
  split
  · rename_i h
    rw [ite_eq_left (drop_site h)];omega
  · omega

variable {s : State} {n m H k : Nat} {l y : Int}

private theorem rows (s : State) (n m H h k : Nat) (y l : Int) (d : Nat)
    (hl : ∀ z, apex s n H z (l-1)=0)
    (hr : ∀ z, apex s n H z (l+m)=0) :
    potential l m h k (apex s n H y) ≤
      potential l m h k (apex s n H (y+d)) + 2 * width k * line y d (row (sites s n) l m) := by
  induction d with
  | zero => simp [line]
  | succ d ih =>
    have hh := cost (apex_fall s n H (y+d)) (hl _) (hr _) h k
    have hu := Nat.mul_le_mul_left (2 * width k) (row_cost s n m H (y+d) l)
    rw [show y+↑(d+1)=y+d+1 by omega,line,Nat.mul_add]
    omega

theorem area (h k : Nat) (d : Nat)
    (hl : ∀ z, apex s n H z (l-1)=0) (hr : ∀ z, apex s n H z (l+m)=0)
    (ht : ∀ x, apex s n H (y+d) x=0) :
    potential l m h k (apex s n H y) ≤ 2 * width k * rangeSize s n := by
  have hu := rows s n m H h k y l d hl hr
  rw [terminal (fun x _ _ => ht x),Nat.zero_add] at hu
  exact Nat.le_trans hu (Nat.mul_le_mul_left _ (grid (sites s n) l y m d))

theorem box (A : List Point) :
    ∃ r : Int, 0 ≤ r ∧ ∀ p ∈ A, -r ≤ p.1 ∧ p.1 ≤ r ∧ p.2 ≤ r := by
  induction A with
  | nil => exact ⟨0,Int.le_refl _,by simp⟩
  | cons p A ih =>
    obtain ⟨r,hr,hp⟩ := ih
    refine ⟨r+p.1.natAbs+p.2.natAbs,by omega,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · omega
    · have := hp z hz;omega

private theorem clear (H : Nat) {x z : Int} (hc : ∀ w : Int, z≤w → (x,w) ∉ sites s n) :
    apex s n H z x = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hh
  obtain ⟨w,hw,hv⟩ := source hh (Nat.le_refl _)
  exact hc w hw (mem_sites (Nat.lt_of_le_of_lt (Nat.zero_le _) hv))

/-- High local time forces a product of a height factor and a number of
scales in the *distinct* queried set. -/
theorem many {p : Point} {h k : Nat}
    (hv : radix (rangeSize s n)^(h+width k) < visits s n p) :
    h * 2^k ≤ 2 * rangeSize s n := by
  let H := h+width k
  obtain ⟨x,y⟩ := p
  obtain ⟨r,hr,hb⟩ := box (sites s n)
  obtain ⟨hx,he,hy⟩ := hb (x,y) (mem_sites (Nat.lt_of_le_of_lt (Nat.zero_le _) hv))
  simp only at hx he hy
  let l := -r
  let m := (r+width k+1-l).toNat
  let d := (r+1-y).toNat
  have hl : ∀ z, apex s n H z (l-1)=0 := by
    intro z
    apply clear
    intro w _ hw
    have := (hb (l-1,w) hw).1
    dsimp only [l] at this;omega
  have hu : ∀ z, apex s n H z (l+m)=0 := by
    intro z
    apply clear
    intro w _ hw
    have := (hb (l+m,w) hw).2.1
    dsimp only [m,l] at this;omega
  have ht : ∀ x, apex s n H (y+d) x=0 := by
    intro z
    apply clear
    intro w hw hh
    have := (hb (z,w) hh).2.2
    dsimp only at this;unfold d at hw;omega
  have hh : H ≤ apex s n H y x := apex_ge (Nat.le_refl _) (Int.le_refl _) hv
  have hi := initial (k:=k) (H:=h) (l:=l) (n:=m) (p:=x) hx
    (by unfold m l;omega) (hl y) hh (apex_slope _ _ _ _)
  have hf := Nat.le_trans hi (area h k d hl hu ht)
  unfold cap at hf
  rw [←Nat.mul_assoc, Nat.mul_right_comm 2 (width k)] at hf
  exact Nat.le_of_mul_le_mul_right hf (width_pos _)

end
end LangtonsAnt.RangePower.Profile
