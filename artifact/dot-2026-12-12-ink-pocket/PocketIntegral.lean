import PocketCurrent

/-!
# Far-wall and side-wall charges in an open pocket

On each side the integrated current costs O((H+K+1) H^d) rather
than O((K+1) H^(d+1)). This saves one power of the height in the
term multiplying the number K of exterior queries.
-/

namespace LangtonsAnt.Mouth.Pocket
open StripRow (view)
open Local (depth slab)
noncomputable section

variable {X Y Z : Int} {s : State} {n W H K : Nat}

theorem five_core (hK : spill X Y W H s n ≤ K) :
    spill (X+↑((W-5)/2)) Y 5 H s n ≤ (3*K+7*H+1)*(4*H+1)^depth W := by
  let L := (W-5)/2
  let R := depth W
  let side := fun p : Point => shelf (1-X-W) Y R H (-p.1,p.2)
  have ha : spill (X+L) Y 5 H s n ≤ spill X Y W H s n +
      tally (fun p => shelf X Y L H p ∨ side p) s n := by
    apply tally_le
    intro p
    simp only [miss,side,shelf,L,R,depth]
    omega
  have hb := tally_le (f:=fun p => shelf X Y L H p ∨ side p)
    (g:=shelf X Y L H) (h:=side) (fun _ h => h) s n
  have ht := series hK L
  have hu := series (X:=1-X-W) (Y:=Y) (W:=W) (H:=H) (s:=view false false s)
    (n:=n) (K:=K) (by rw [spill_mirror]; exact hK) R
  rw [tally_mirror] at hu
  have hm := Nat.mul_le_mul_left (6*K+14*H+2)
    (Nat.pow_le_pow_right (show 0<4*H+1 by omega) (show L≤R by unfold L R depth; omega))
  have he : (6*K+14*H+2)*(4*H+1)^R = 2*((3*K+7*H+1)*(4*H+1)^R) := by
    rw [←Nat.mul_assoc,show 2*(3*K+7*H+1)=6*K+14*H+2 by omega]
  change spill (X+L) Y 5 H s n ≤ (3*K+7*H+1)*(4*H+1)^R
  unfold side at ha hb
  omega

theorem crossings_bound (hK : spill X Y W H s n ≤ K) :
    crossings Y s n ≤ (66*K+166*H+24)*(4*H+1)^depth W := by
  have hi := five_core hK
  have hv := five (X+↑((W-5)/2)) Y H s n
  have hp : 0<(4*H+1)^depth W := Nat.pow_pos (by omega)
  have hh := Nat.le_mul_of_pos_right H hp
  simp only [Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at hi ⊢
  omega

theorem row (hK : spill X Y W H s n ≤ K) (hz : Y≤Z) :
    tally (fun p => p.2=Z) s n ≤ 4*((33*K+83*H+13)*(4*H+1)^depth W) := by
  have hl := crossings_bound (Nat.le_trans (spill_mono X W H s n hz) hK)
  have hu := crossings_bound (Nat.le_trans (spill_mono X W H s n (Z:=Z+1) (by omega)) hK)
  have hr := row_visits Z s n
  have hn : initial Z s≤1 := by unfold initial; split <;> omega
  have hp : 0<(4*H+1)^depth W := Nat.pow_pos (by omega)
  simp only [Nat.add_mul,Nat.mul_assoc] at hl hu ⊢
  omega

theorem band (hK : spill X Y W H s n ≤ K) (r : Nat) :
    slab Y r s n ≤ r*(4*((33*K+83*H+13)*(4*H+1)^depth W)) := by
  induction r with
  | zero =>
    have he : slab Y 0 s n=0 := tally_empty (by intro p; unfold Local.zone; omega) s n
    rw [he]
    omega
  | succ r ih =>
    have hh := row hK (Z:=Y+r) (by omega)
    rw [Local.slab_succ,Nat.succ_mul]
    omega

theorem total (hK : spill X Y W H s n ≤ K) :
    upper Y s n ≤ (33*K+83*H+13)*(4*H+1)^(depth W+1) := by
  have he : upper Y s n ≤ spill X Y W H s n + slab Y H s n :=
    tally_le (by intro p; unfold miss Local.zone; omega) s n
  have hv := band hK H
  have hp : 0<(4*H+1)^depth W := Nat.pow_pos (by omega)
  have hk := Nat.le_mul_of_pos_right (33*K+83*H+13) hp
  rw [Nat.pow_succ,←Nat.mul_assoc (33*K+83*H+13),
    Nat.mul_comm ((33*K+83*H+13)*(4*H+1)^depth W),Nat.add_mul,Nat.one_mul,
    Nat.mul_assoc 4 H,Nat.mul_left_comm 4 H]
  omega

end
end LangtonsAnt.Mouth.Pocket
