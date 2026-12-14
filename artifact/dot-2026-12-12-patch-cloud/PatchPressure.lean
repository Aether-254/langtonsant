import PatchHeight

/-!
# A subexponential price in patch size for exterior leakage
-/

namespace LangtonsAnt.RangePower.Patch
open Profile (Fall width width_eq cap radix radix_pos exponent line potential cost
  line_mono row drops grid box initial terminal)
noncomputable section

variable {p : Point} {s : State} {n K k h : Nat} {A : List Point}

private theorem shift (U : Int → Int → Nat) (l y : Int) (m d : Nat)
    (hl : ∀ z, U z (l-1)=0) (hr : ∀ z, U z (l+m)=0)
    (hf : ∀ z, Fall (U z) (U (z+1)))
    (ha : ∀ z x, U (z+1) x < U z x → (x,z) ∈ A) (h k : Nat) :
    potential l m h k (U y) ≤ potential l m h k (U (y+d)) +
      2*width k * line y d (row A l m) := by
  induction d with
  | zero => simp [line]
  | succ d ih =>
    have hh := cost (hf (y+d)) (hl _) (hr _) h k
    have hd : line l m (drops (U (y+d)) (U (y+d+1))) ≤ row A l m (y+d) := by
      apply line_mono
      intro x _ _
      unfold drops Profile.hit
      split
      · rename_i hq
        rw [ite_eq_left (ha _ _ hq)];omega
      · omega
    have hu := Nat.mul_le_mul_left (2*width k) hd
    rw [show y+↑(d+1)=y+d+1 by omega,line,Nat.mul_add]
    omega

/-- Only the size of the chosen patch is charged. -/
theorem Guard.many (g : Guard s n A K) (hk : 0<K) (hp : p∈A)
    (hv : limit A K (h+width k) < visits s n p) :
    h * 2^k ≤ 2*A.length := by
  let H := h+width k
  let U := height s n A K H
  obtain ⟨x,y⟩ := p
  obtain ⟨r,hr,hb⟩ := box A
  obtain ⟨hx,he,hy⟩ := hb (x,y) hp
  simp only at hx he hy
  let l := -r
  let m := (r+width k+1-l).toNat
  let d := (r+1-y).toNat
  have hl : ∀ z, U z (l-1)=0 := by
    intro z
    apply cold
    intro w _ hw
    have := (hb (l-1,w) hw).1
    dsimp only [l] at this;omega
  have hu : ∀ z, U z (l+m)=0 := by
    intro z
    apply cold
    intro w _ hw
    have := (hb (l+m,w) hw).2.1
    dsimp only [m,l] at this;omega
  have ht : ∀ z, U (y+d) z=0 := by
    intro z
    apply cold
    intro w hw hh
    have := (hb (z,w) hh).2.2
    dsimp only at this;unfold d at hw;omega
  have hh : H ≤ U y x := start (Nat.le_refl _) (Int.le_refl _) hp hv
  have hi := initial (k:=k) (H:=h) (l:=l) (n:=m) (p:=x) hx
    (by unfold m l;omega) (hl y) hh (g.slope hk H y)
  have hs := shift (A:=A) U l y m d hl hu (g.fall hk H) (fun _ _ => change_mem) h k
  rw [terminal (fun x _ _ => ht x),Nat.zero_add] at hs
  have hf := Nat.le_trans hi (Nat.le_trans hs (Nat.mul_le_mul_left _ (grid A l y m d)))
  unfold cap at hf
  rw [←Nat.mul_assoc, Nat.mul_right_comm 2 (width k)] at hf
  exact Nat.le_of_mul_le_mul_right hf (Profile.width_pos _)

def fee (m k : Nat) := radix m ^ exponent m k

theorem fee_pos (m k : Nat) : 0 < fee m k := Nat.pow_pos (radix_pos _)

theorem fee_mono {i j : Nat} (h : i≤j) (k : Nat) : fee i k ≤ fee j k := by
  apply Nat.le_trans (Nat.pow_le_pow_left (by unfold radix;omega : radix i ≤ radix j) _)
  apply Nat.pow_le_pow_right (radix_pos j)
  unfold exponent
  have := Nat.div_le_div_right (by omega : 2*i ≤ 2*j) (c:=2^k)
  omega

/-- The exterior-boundary hypothesis involves no remote sites. Neither
simple connectivity nor a bound on the shape of A is required. -/
theorem Guard.pressure (g : Guard s n A K) (hk : 0<K) (hp : p∈A) (k : Nat) :
    visits s n p ≤ fee A.length k * K := by
  apply Nat.le_of_not_gt
  intro hv
  unfold fee exponent at hv
  rw [←width_eq] at hv
  have hu := g.many (k:=k) (h:=2*A.length/2^k+1) hk hp hv
  exact Nat.not_lt_of_ge hu (Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (Nat.pow_pos (by decide)))

/-- Relative leakage across the exterior edge: if the peak beats the
absolute fee then some adjacent exterior site pays at least its share. -/
theorem spill (hp : p ∈ A) (hv : fee A.length k < visits s n p) :
    ∃ q, Rim A q ∧ visits s n p ≤ fee A.length k * visits s n q := by
  apply Classical.byContradiction
  intro hc
  let M := fee A.length k
  let K := (visits s n p - 1)/M
  have hm : 0<M := fee_pos _ _
  have hk : 0<K := (Nat.le_div_iff_mul_le hm).mpr (by rw [Nat.one_mul];exact
    (by unfold M;omega))
  have hg : Guard s n A K := by
    intro q hq
    have he : M * visits s n q < visits s n p :=
      Nat.lt_of_not_ge (fun hh => hc ⟨q,hq,hh⟩)
    apply (Nat.le_div_iff_mul_le hm).mpr
    rw [Nat.mul_comm]
    omega
  have hu : visits s n p ≤ M*K := hg.pressure hk hp k
  have ht : M*K ≤ visits s n p-1 := Nat.mul_div_le _ _
  omega

end
end LangtonsAnt.RangePower.Patch
