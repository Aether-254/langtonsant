import PascalSpread

/-!
# Unshifted product and time outside a hyperbolic cross

The axes themselves are entirely free. A single window witnessing
large shifted product either already works or can be repaired by a
two-step diagonal move within that same window.
-/

namespace LangtonsAnt.RangePower.Pascal
open Mouth (tally tally_progress tally_end)
noncomputable section
open scoped Classical

def product (c p : Point) := dx c p * dy c p

private def tilt (p q : Point) :=
  (p.1=q.1+1 ∨ p.1=q.1-1) ∧ (p.2=q.2+1 ∨ p.2=q.2-1)

private theorem diagonal (s : State) : tilt (run s 2).pos s.pos := by
  have he : (run s 2).pos =
      move (move s.pos (turn (s.board s.pos) s.dir))
        (turn (readColor s 1) (turn (s.board s.pos) s.dir)) := rfl
  rw [he]
  cases s.dir <;> cases s.board s.pos <;> cases readColor s 1 <;>
    constructor <;> first | left;rfl | right;rfl

private theorem beside (s : State) {i n : Nat} (hn : 4≤n) (hi : i<n) :
    ∃ j<n, tilt (run s i).pos (run s j).pos := by
  by_cases hl : 2≤i
  · have hh := diagonal (run s (i-2))
    rw [←run_add,Nat.sub_add_cancel hl] at hh
    exact ⟨i-2,by omega,hh⟩
  · have hh := diagonal (run s i)
    rw [←run_add] at hh
    refine ⟨i+2,by omega,?_⟩
    unfold tilt at hh ⊢;omega

private theorem repair (c : Point) {p q : Point} (h : tilt p q) :
    spread c p ≤ 4*product c p ∨ spread c p ≤ max 2 (4*product c q) := by
  by_cases hx : dx c p=0
  · right
    have he : dx c q=1 ∧ dy c p≤dy c q+1 := by unfold tilt dx dy at *;omega
    rw [spread,hx,product,he.1,Nat.one_mul,Nat.one_mul]
    omega
  by_cases hy : dy c p=0
  · right
    have he : dy c q=1 ∧ dx c p≤dx c q+1 := by unfold tilt dx dy at *;omega
    rw [spread,hy,product,he.1,Nat.mul_one,Nat.mul_one]
    omega
  left
  have hh := Nat.mul_le_mul (by omega : dx c p+1≤2*dx c p) (by omega : dy c p+1≤2*dy c p)
  rw [Nat.mul_mul_mul_comm 2 (dx c p) 2] at hh
  exact hh

variable {s : State} {c : Point} {n h M : Nat}

theorem unshifted (s : State) (c : Point) (hn : 0<n) :
    ∃ i<n, n.log2^2 ≤ 81*max 2 (4*product c (run s i).pos) := by
  by_cases hd : 4≤n
  · obtain ⟨i,hi,hp⟩ := attained s c hn
    obtain ⟨j,hj,hq⟩ := beside s hd hi
    rcases repair c hq with hr | hr
    · exact ⟨i,hi,Nat.le_trans hp (Nat.mul_le_mul_left _
        (Nat.le_trans hr (Nat.le_max_right _ _)))⟩
    · exact ⟨j,hj,Nat.le_trans hp (Nat.mul_le_mul_left _ hr)⟩
  · have hl : n.log2<2 := (Nat.log2_lt (by omega : n≠0)).mpr (by omega)
    have hh := Nat.pow_le_pow_left (by omega : n.log2≤1) 2
    exact ⟨0,hn,by omega⟩

theorem window_product (s : State) (c : Point) (t : Nat) (hn : 13≤n.log2) :
    ∃ i<n, n.log2^2 ≤ 324*product c (run s (t+i)).pos := by
  have hu : 0<n := Nat.pos_of_ne_zero (by intro h;simp [h] at hn)
  obtain ⟨i,hi,hh⟩ := unshifted (run s t) c hu
  have ht := Nat.pow_le_pow_left hn 2
  exact ⟨i,hi,by rw [run_add];omega⟩

theorem leave (s : State) (c : Point) (t : Nat) (hh : 81*max 2 (4*M)<h^2) :
    ∃ i<2^h, M < product c (run s (t+i)).pos := by
  obtain ⟨i,hi,he⟩ := unshifted (run s t) c (Nat.pow_pos (n:=h) (by decide : 0<2))
  have hl : h≤(2^h).log2 :=
    (Nat.le_log2 (Nat.ne_of_gt (Nat.pow_pos (by decide : 0<2)))).mpr (Nat.le_refl _)
  have := Nat.le_trans (Nat.pow_le_pow_left hl 2) he
  exact ⟨i,hi,by rw [run_add];omega⟩

theorem outside (s : State) (c : Point) (n : Nat) (hh : 81*max 2 (4*M)<h^2) :
    n/2^h ≤ tally (fun p => M < product c p) s n := by
  let F := fun p => M < product c p
  have ht (k : Nat) : k ≤ tally F s (k*2^h) := by
    induction k with
    | zero => omega
    | succ k ih =>
      obtain ⟨i,hi,hp⟩ := leave s c (k*2^h) hh
      have hv : F (run s (k*2^h+i)).pos := hp
      have h₁ := tally_progress F s (Nat.le_add_right (k*2^h) i)
      have h₂ := tally_progress F s (by omega : k*2^h+i+1≤k*2^h+2^h)
      rw [tally_end,ite_eq_left hv] at h₂
      rw [Nat.succ_mul]
      exact Nat.le_trans (Nat.succ_le_succ (Nat.le_trans ih h₁)) h₂
  exact Nat.le_trans (ht _) (tally_progress F s (Nat.div_mul_le_self n (2^h)))

end
end LangtonsAnt.RangePower.Pascal
