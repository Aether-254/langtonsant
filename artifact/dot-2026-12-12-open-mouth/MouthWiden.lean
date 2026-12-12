import MouthWall

/-!
# Widening the open pocket

Charge all positions on or above Y but outside the W × H pocket.
The two side layers contribute geometric sums, while the five-column
core pays the linear return charge. All motion below the opening is
unrestricted and uncharged.
-/

namespace LangtonsAnt.Mouth
open StripRow (view view_run)
noncomputable section
open scoped Classical

variable {X Y : Int} {s : State} {n W H L R K : Nat}

theorem tally_mirror (f : Point → Prop) (s : State) (n : Nat) :
    tally f (view false false s) n = tally (fun p => f (-p.1,p.2)) s n := by
  unfold tally times
  congr 2
  funext i
  rw [view_run]
  rfl

theorem spill_mirror (X Y : Int) (W H : Nat) (s : State) (n : Nat) :
    spill (1-X-W) Y W H (view false false s) n = spill X Y W H s n := by
  unfold spill
  rw [tally_mirror]
  apply congrArg (fun f => tally f s n)
  funext p
  apply propext
  simp only [miss]
  omega

theorem core (hw : W=L+5+R) (hK : spill X Y W H s n ≤ K)
    (e : Nat) (hl : L+1≤e) (hr : R+1≤e) :
    spill (X+L) Y 5 H s n ≤ (K+2)*(4*H+1)^e := by
  let right := fun p : Point => shelf (1-X-W) Y R H (-p.1,p.2)
  have ha := tally_le (f:=miss (X+L) Y 5 H) (g:=miss X Y W H)
    (h:=fun p => shelf X Y L H p ∨ right p)
    (by intro p; simp only [miss,right,shelf]; omega) s n
  have hb := tally_le (f:=fun p => shelf X Y L H p ∨ right p)
    (g:=shelf X Y L H) (h:=right) (fun _ h => h) s n
  change spill (X+L) Y 5 H s n ≤ spill X Y W H s n + _ at ha
  have ht := left_series hK L
  have hu := left_series (X:=1-X-W) (Y:=Y) (W:=W) (H:=H) (s:=view false false s)
    (n:=n) (K:=K) (by rw [spill_mirror]; exact hK) R
  rw [tally_mirror] at hu
  have hm := Nat.le_mul_of_pos_right (2*K+4) (show 0<4*H+1 by omega)
  have h₀ := Nat.mul_le_mul_left (2*K+4) (Nat.pow_le_pow_right (show 0<4*H+1 by omega) hl)
  have h₁ := Nat.mul_le_mul_left (2*K+4) (Nat.pow_le_pow_right (show 0<4*H+1 by omega) hr)
  have he : (2*K+4)*(4*H+1)^e = 2*((K+2)*(4*H+1)^e) := by
    rw [←Nat.mul_assoc,show 2*(K+2)=2*K+4 by omega]
  unfold right at ha hb
  omega

def degree (W : Nat) := max 1 ((W-2)/2)

theorem core_bound (hK : spill X Y W H s n ≤ K) :
    spill (X+↑((W-5)/2)) Y 5 H s n ≤ (K+2)*(4*H+1)^degree W := by
  by_cases h : 5≤W
  · exact core (L:=(W-5)/2) (R:=(W-4)/2) (by omega) hK _
      (by unfold degree; omega) (by unfold degree; omega)
  have hh : spill (X+↑((W-5)/2)) Y 5 H s n ≤ spill X Y W H s n := by
    apply tally_mono
    intro p
    unfold miss
    omega
  have hp : 0<(4*H+1)^degree W := Nat.pow_pos (by omega)
  exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ hp)

/-- W columns by H rows immediately above Y. K bounds all queries on
the upper side that miss this pocket; n counts transitions. -/
theorem through (hK : spill X Y W H s n ≤ K) :
    crossings Y s n ≤ (22*K+47)*(4*H+1)^degree W := by
  have hc := core_bound hK
  have he := five (X+↑((W-5)/2)) Y H s n
  have ha := Nat.pow_le_pow_right (show 0<4*H+1 by omega)
    (show 1≤degree W by unfold degree; omega)
  rw [Nat.pow_one] at ha
  rw [Nat.add_mul,Nat.mul_assoc]
  rw [Nat.add_mul] at hc
  omega

theorem confined (X Y : Int) (W H : Nat) (s : State) (n : Nat)
    (h : ∀ i, i<n → Y≤(run s i).pos.2 →
      X≤(run s i).pos.1 ∧ (run s i).pos.1<X+W ∧ (run s i).pos.2<Y+H) :
    crossings Y s n ≤ 47*(4*H+1)^degree W := by
  have he : spill X Y W H s n=0 := by
    apply List.length_eq_zero_iff.mpr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    obtain ⟨hm,he⟩ := List.mem_filter.mp hi
    have hh : miss X Y W H (run s i).pos := of_decide_eq_true he
    have := h i (List.mem_range.mp hm) hh.1
    unfold miss at hh
    omega
  exact through (Nat.le_of_eq he)

end
end LangtonsAnt.Mouth
