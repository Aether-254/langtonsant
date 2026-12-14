import DawnPermit

/-!
# Forced flight with all eleven launches in the active component

With no passive card left, the packed one-based column and row index
suffice. A premature return west violates the reserved cut traffic;
a complete period violates one of the six checked bit probes.
-/

namespace LangtonsAnt.FreshPieces.Dawn
open EastExcursionReplay
open Tenth (count counts_mono Allowed Inside nibble travel)

variable {s : State} {P t e f r₁ r₂ r₃ b a q v w : Nat}
  {X Y y parity : Int} {W : Ink}

theorem index_slot {p : Point} (h : Allowed p) : indexPoint (Eight.slot p)=p := by
  unfold Allowed at h
  rw [Prod.ext_iff]; simp only [indexPoint,Eight.slot]; omega

private theorem bump_eq {p : Point} (h : Inside p) (d : Direction) (v j : Nat) :
    (if Eight.slot p%16=j ∧ (Eight.jump (Eight.slot p) d)%16=j+1 then v+1 else v) =
      bump (j:Int) v p (move p d) := by
  obtain ⟨h₁,h₂,h₃⟩ := travel h d
  have ha : Allowed p := by unfold Inside at h; unfold Allowed; omega
  rw [h₂,nibble ha,nibble h₁,bump]
  split <;> split <;> omega

theorem bump_count {j : Int} (hv : v+w ≤ count s t (X+j)) :
    bump j v (rel X Y (run s t).pos) (rel X Y (run s (t+1)).pos)+w ≤
      count s (t+1) (X+j) := Tenth.bump_count hv

theorem solid_sound (h : Data s P X y) (hc : Crossing X s e)
    (hx : (run s (e+1)).pos=(X,Y))
    (hi : Initial X Y (run s (e+1)) a W)
    (hs : solid f b a q v w (Eight.slot (rel X Y (run s t).pos)) (run s t).dir=true)
    (ha : Linked X Y parity 0 r₁ r₂ r₃ (run s t) b W)
    (hp : Allowed (rel X Y (run s t).pos))
    (h₀ : 11≤count s t X)
    (h₁ : q+r₁≤count s t (X+1)) (h₂ : v+r₂≤count s t (X+2))
    (h₃ : w+r₃≤count s t (X+3))
    (ht : e+1≤t) (ht' : t≤e+1+P) (hf : t+f=e+1+134) : False := by
  have hd := (crossing_pose hc).2
  have hclear : Eight.Clear X Y 0 W := by intro r hr; simp [Eight.live] at hr
  induction f generalizing t b q v w with
  | zero =>
    rw [solid,index_slot hp] at hs
    have := before_end h hx hd ha hi hclear (fun _ => rfl) hf ht' hs
    have := h.periods
    omega
  | succ f ih =>
    rw [solid,index_slot hp,Bool.and_eq_true] at hs
    have hle := before_end h hx hd ha hi hclear (fun _ => rfl) hf ht' hs.1
    obtain ⟨hu₁,hu₂,hu₃,hu₄,hwest⟩ := h.reserves hc ht hle
    have hnib := nibble hp
    have hstep := hs.2
    split at hstep
    · rename_i hbad
      have hge : X≤(run s t).pos.1 := Int.le_of_not_gt (fun hw => by have := (hwest hw).1;omega)
      rw [hnib] at hbad
      simp only [rel] at hbad
      omega
    rename_i hok
    rw [Bool.and_eq_true,decide_eq_true_eq] at hstep
    have hin : Inside (rel X Y (run s t).pos) := by
      have := hstep.1
      unfold Allowed at hp
      unfold Inside
      unfold Eight.slot at *
      omega
    have hframe : Eight.Frame (rel X Y (run s t).pos) := by
      unfold Inside at hin; unfold Eight.Frame; omega
    have hu := empty_ink ha (run s t).pos
    have he : Eight.slot (rel X Y (run s t).pos)-1 = Eight.cell (rel X Y (run s t).pos) := by
      unfold Inside at hin; unfold Eight.slot Eight.cell; omega
    have hnext := hstep.2
    dsimp only at hnext
    rw [bump_eq hin _ q 1,bump_eq hin _ v 2,bump_eq hin _ w 3,(travel hin _).2.1,he] at hnext
    have hh : solid f (b ^^^ 2^Eight.cell (rel X Y (run s t).pos)) a
        (bump 1 q (rel X Y (run s t).pos) (rel X Y (run s (t+1)).pos))
        (bump 2 v (rel X Y (run s t).pos) (rel X Y (run s (t+1)).pos))
        (bump 3 w (rel X Y (run s t).pos) (rel X Y (run s (t+1)).pos))
        (Eight.slot (rel X Y (run s (t+1)).pos)) (run s (t+1)).dir = true := by
      simp only [run_succ,step,ha.read hframe hu,rel_move]
      exact hnext
    have hp' : Allowed (rel X Y (run s (t+1)).pos) := by
      simp only [run_succ,step,rel_move]
      exact (travel hin _).1
    exact ih hh (ha.step hframe hu) hp' (Nat.le_trans h₀ (counts_mono _ _ (by omega)))
      (bump_count h₁) (bump_count h₂) (bump_count h₃) (by omega) hle (by omega)

#print axioms solid_sound

end LangtonsAnt.FreshPieces.Dawn
