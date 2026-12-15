import HaloPermit
import HaloLane

/-!
# Forced flight with all twelve launches in the active component

With no passive card left, the packed one-based column and row index
suffice. A premature return west violates the reserved cut traffic;
a complete period violates one of the eight checked bit probes.
-/

namespace LangtonsAnt.FreshPieces.Halo
open EastExcursionReplay
open Tenth (count counts_mono Allowed Inside nibble travel bump bump_count)

variable {s : State} {P t e f r₁ r₂ r₃ b a q v w : Nat}
  {X Y y parity : Int} {W : Ink}

theorem direct_sound (h : Data s P X y) (hc : Crossing X s e)
    (hx : (run s (e+1)).pos=(X,Y))
    (hi : Initial X Y (run s (e+1)) a W)
    (hs : direct f b a (pack 12 q v w) (Eight.slot (rel X Y (run s t).pos)) (run s t).dir=true)
    (ha : Linked X Y parity 0 r₁ r₂ r₃ (run s t) b W)
    (hp : Allowed (rel X Y (run s t).pos))
    (h₀ : 12≤count s t X)
    (h₁ : q+r₁≤count s t (X+1)) (h₂ : v+r₂≤count s t (X+2))
    (h₃ : w+r₃≤count s t (X+3))
    (ht : e+1≤t) (ht' : t≤e+1+P) (hf : t+f=e+1+146) : False := by
  have hd := (crossing_pose hc).2
  have hclear : Eight.Clear X Y 0 W := by intro r hr; simp [Eight.live] at hr
  induction f generalizing t b q v w with
  | zero =>
    rw [direct,index_slot hp] at hs
    have := before_end h hx hd ha hi hclear (fun _ => rfl) hf ht' hs
    have := h.periods
    omega
  | succ f ih =>
    rw [direct,index_slot hp,Bool.and_eq_true] at hs
    have hle := before_end h hx hd ha hi hclear (fun _ => rfl) hf ht' hs.1
    obtain ⟨hh₀,hwest⟩ := h.reserves hc ht hle
    have hcr : Credits 12 q v w := hh₀.reduce h₀ (by omega) (by omega) (by omega)
    have hnib := nibble hp
    have hge : X≤(run s t).pos.1 := Int.le_of_not_gt (fun hw => by have := (hwest hw).1;omega)
    have hcol : Eight.slot (rel X Y (run s t).pos)%16 ≠ 0 := by
      rw [hnib]
      simp only [rel]
      omega
    have hstep := hs.2
    simp only [hcr.no_over, Bool.false_or,beq_iff_eq,hcol,ite_false,Bool.and_eq_true,Nat.ble_eq] at hstep
    have hin : Inside (rel X Y (run s t).pos) := by
      have := hstep.1
      unfold Allowed at hp
      unfold Inside
      unfold Eight.slot at *
      omega
    have hframe : Eight.Frame (rel X Y (run s t).pos) := by
      unfold Inside at hin; unfold Eight.Frame; omega
    have hu := empty_ink ha (run s t).pos
    have hnext := hstep.2
    rw [renew_pack hin,(travel hin _).2.1,slot_cell hin] at hnext
    have hh : direct f (b ^^^ 2^Eight.cell (rel X Y (run s t).pos)) a
      (pack 12
        (bump 1 q (rel X Y (run s t).pos) (rel X Y (run s (t+1)).pos))
        (bump 2 v (rel X Y (run s t).pos) (rel X Y (run s (t+1)).pos))
        (bump 3 w (rel X Y (run s t).pos) (rel X Y (run s (t+1)).pos)))
        (Eight.slot (rel X Y (run s (t+1)).pos)) (run s (t+1)).dir = true := by
      simp only [run_succ,step,ha.read hframe hu,rel_move]
      exact hnext
    have hp' : Allowed (rel X Y (run s (t+1)).pos) := by
      simp only [run_succ,step,rel_move]
      exact (travel hin _).1
    exact ih hh (ha.step hframe hu) hp' (Nat.le_trans h₀ (counts_mono _ _ (by omega)))
      (bump_count h₁) (bump_count h₂) (bump_count h₃) (by omega) hle (by omega)

#print axioms direct_sound

end LangtonsAnt.FreshPieces.Halo
