import SurgeBudget

/-!
# A vertical tower counted only above the chosen level

The ledger need not know how profile heights are measured. A drop
must occur at a listed site, and each positive column must be backed
by a listed site at or above it.
-/

namespace LangtonsAnt.RangePower.Surge
open Profile (line line_mono line_mul hit row grid drops box)
noncomputable section

def future (A : List Point) (y : Int) := A.filter (fun p => decide (y≤p.2))

structure Tower (U : Int → Int → Nat) (A : List Point) (k J C D H : Nat) : Prop where
  positive : 0<D
  permit : ∀ y, Nonempty (Permit (U y) (U (y+1)) k J C D H)
  source : ∀ y x, 0 < U y x → ∃ z : Int, y≤z ∧ (x,z)∈A
  charge : ∀ y x, U (y+1) x < U y x → (x,y)∈A

namespace Tower

variable {U : Int → Int → Nat} {A : List Point} {k J C D H : Nat} {x y l : Int} {n : Nat}
variable (T : Tower U A k J C D H)

include T in
theorem slope (y x z : Int) : U y x ≤ U y z + (x-z).natAbs := by
  obtain ⟨P⟩ := T.permit (y-1)
  have hh := P.slope x z
  rwa [show y-1+1=y by omega] at hh

include T in
theorem rise (hl : ∀ z, U z (l-1)=0) (hr : ∀ z, U z (l+n)=0)
    (y : Int) (d : Nat) :
    potential l n H k (U y) ≤ potential l n H k (U (y+d)) +
      allowance J C k * span k * line y d (row (future A y) l n) := by
  induction d with
  | zero => simp [line]
  | succ d ih =>
    obtain ⟨P⟩ := T.permit (y+d)
    have hh := P.cost T.positive (hl _) (hr _)
    have hd : line l n (drops (U (y+d)) (U (y+d+1))) ≤ row (future A y) l n (y+d) := by
      apply line_mono
      intro w _ _
      unfold drops hit
      split
      · rename_i he
        have hm : (w,y+d) ∈ future A y :=
          List.mem_filter.mpr ⟨T.charge _ _ he,by simp;omega⟩
        rw [ite_eq_left hm];omega
      · exact Nat.zero_le _
    have hu := Nat.mul_le_mul_left (allowance J C k * span k) hd
    rw [show y+↑(d+1)=y+d+1 by omega,line,Nat.mul_add]
    omega

include T in
theorem depth (hh : H+span k ≤ U y x) :
    H * 2^k ≤ allowance J C k * (future A y).length := by
  obtain ⟨r,_,hb⟩ := box A
  obtain ⟨z,hz,hp⟩ := T.source y x (by have := span_pos k;omega)
  obtain ⟨hx,he,_⟩ := hb (x,z) hp
  simp only at hx he
  let l := -r
  let m := (r+span k+1-l).toNat
  let d := (r+1-y).toNat
  have hl : ∀ w, U w (l-1)=0 := by
    intro w
    apply Nat.eq_zero_of_not_pos
    intro hv
    obtain ⟨q,_,ha⟩ := T.source _ _ hv
    have := (hb (l-1,q) ha).1
    dsimp only [l] at this;omega
  have hu : ∀ w, U w (l+m)=0 := by
    intro w
    apply Nat.eq_zero_of_not_pos
    intro hv
    obtain ⟨q,_,ha⟩ := T.source _ _ hv
    have := (hb (l+m,q) ha).2.1
    dsimp only [m,l] at this;omega
  have ht : ∀ w, U (y+d) w=0 := by
    intro w
    apply Nat.eq_zero_of_not_pos
    intro hv
    obtain ⟨q,hq,ha⟩ := T.source _ _ hv
    have := (hb (w,q) ha).2.2
    dsimp only at this
    unfold d at hq;omega
  have hi := initial (l:=l) (n:=m) (p:=x) hx (by unfold m l;omega) (hl y) hh (T.slope _)
  have hs := T.rise hl hu y d
  rw [terminal (fun x _ _ => ht x),Nat.zero_add] at hs
  have hf := Nat.le_trans hi (Nat.le_trans hs
    (Nat.mul_le_mul_left _ (grid (future A y) l y m d)))
  unfold prize at hf
  rw [←Nat.mul_assoc,Nat.mul_right_comm (allowance _ _ _) (span k)] at hf
  exact Nat.le_of_mul_le_mul_right hf (span_pos k)

end Tower
end
end LangtonsAnt.RangePower.Surge
