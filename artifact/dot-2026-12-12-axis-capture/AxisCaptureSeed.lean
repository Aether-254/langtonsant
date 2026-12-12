import AxisCaptureBank
import TenSeed
import SingleFlipReduction
import Symmetry

/-!
# A northeast standard seed or an early west return

The rotated seed looks north and may include cells to the west
of the ant. Being eight columns into the fresh region ensures that
even the southwestern edge of this test is still on or east of X.
-/
namespace LangtonsAnt.FreshPieces.Seven.Rendezvous

def Won (s : State) : Prop := ∃ T, StandardHighwayFrom s T (2,2)

variable {s : State} {X Y : Int} {b f t N : Nat}

theorem target_sound
    (h : target b (rel X Y s.pos) s.dir=true)
    (hw : Bank s X Y b) : Won s := by
  rw [target,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hd,hx⟩,ht⟩ := h
  simp only [rel] at hx
  let B := s.pos.2-s.pos.1-2
  have hm : WidthTen.CellMask s.pos.2 B (rotateState .east s).board canon := by
    intro p hp hlo hhi
    let i := (p.1-s.pos.2).toNat
    let j := (weight p-B).toNat
    have hi' : (i:Int)=p.1-s.pos.2 := by dsimp [i]; omega
    have hj' : (j:Int)=weight p-B := by dsimp [j]; omega
    have hj : j<11 := by omega
    have hr : X≤(-p.2,p.1).1 := by
      simp only
      unfold weight at hhi
      dsimp only [B] at hhi
      omega
    let q := rel X Y s.pos
    have he : rel X Y (-p.2,p.1)=(q.1+(i:Int)+2-j,q.2+(i:Int)) := by
      unfold weight at hj'
      dsimp only [B] at hj'
      apply Prod.ext <;> simp only [q,rel] <;> omega
    change s.board (-p.2,p.1) = canon.testBit (11*i+j)
    rw [hw _ hr,he]
    by_cases hi : i<32
    · have h₁ := List.all_eq_true.mp ht i (List.mem_range.mpr hi)
      have h₂ := List.all_eq_true.mp h₁ j (List.mem_range.mpr hj)
      simpa only [beq_iff_eq] using h₂
    · have hbound : 32≤q.1+(i:Int)+2-j := by simp only [q,rel]; omega
      rw [tint,ite_eq_right (by simp only; omega)]
      symm
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show canon<2^66 by decide)
        (Nat.pow_le_pow_right (by decide) (by omega)))
  have hy : weight (rotateState .east s).pos=B+2 := by
    simp only [weight,rotateState,rotatePoint,B]; omega
  have he : (rotateState .east s).dir=.east := by
    simp [rotateState,rotateDir,hd,Direction.right]
  obtain ⟨T,hT⟩ := WidthTen.canonical_seed rfl hy he hm
  have hback := hT.rotate (inverseRotation .east)
  rw [rotateState_inverse] at hback
  exact ⟨T,by simpa [inverseRotation,rotatePoint] using hback⟩

theorem follow_sound
    (h : follow f b (rel X Y (run s t).pos) (run s t).dir=true)
    (hw : Bank (run s t) X Y b)
    (ht : t≤N) (he : X+18 ≤ (run s N).pos.1) :
    Won s ∨ Retreat s X t N := by
  induction f generalizing t b with
  | zero =>
    rw [follow] at h
    obtain ⟨T,hT⟩ := target_sound h hw
    exact .inl ⟨_,hT.of_run⟩
  | succ f ih =>
    rw [follow] at h
    split at h
    · rename_i hwest
      simp only [rel] at hwest
      exact .inr ⟨t,Nat.le_refl _,ht,by omega⟩
    rename_i hwest
    rw [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hu,hy⟩ := h.1
    have hf : frame (rel X Y (run s t).pos) := ⟨by omega,by omega,hy⟩
    simp only [rel] at hu
    have ht' : t+1≤N := by
      by_cases ht0 : t=N
      · rw [ht0] at hu; omega
      · omega
    have h' : follow f (b ^^^ 2^index (rel X Y (run s t).pos))
        (rel X Y (run s (t+1)).pos) (run s (t+1)).dir=true := by
      simp only [run_succ,step,hw.current hf,rel_move]
      exact h.2
    rcases ih h' (hw.step hf) ht' with hwin|hr
    · exact .inl hwin
    · exact .inr (hr.weaken (by omega))

theorem finish (h : solid f b (rel X Y (run s t).pos) (run s t).dir=true)
    (hw : Lone (run s t) X Y b)
    (ht : t≤N) (he : X+18 ≤ (run s N).pos.1) :
    Won s ∨ Retreat s X t N := by
  induction f generalizing t b with
  | zero => contradiction
  | succ f ih =>
    rw [solid] at h
    split at h
    · rename_i hwest
      simp only [rel] at hwest
      exact .inr ⟨t,Nat.le_refl _,ht,by omega⟩
    rename_i hwest
    split at h
    · rename_i h8
      simp only [ready,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
      have ha := List.all_eq_true.mp checked _ h.2
      simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at ha
      have hh : follow (duration b (rel X Y (run s t).pos).2) (spread 64 b)
          (rel X Y (run s t).pos) (run s t).dir = true := by
        rw [h.1,←Prod.eta (rel X Y (run s t).pos),h8]
        exact ha.2
      exact follow_sound hh (widen hw ha.1) ht he
    rw [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hu,hy⟩ := h.1
    have hf : Frame (rel X Y (run s t).pos) := ⟨by omega,hu,hy⟩
    simp only [rel] at hu
    have ht' : t+1≤N := by
      by_cases ht0 : t=N
      · rw [ht0] at hu; omega
      · omega
    have link : Linked library X Y 0 0 (run s t) b (fun _ => False) :=
      ⟨.nil,fun _ _ hf => hf,fun r hr => by simpa using hw r hr⟩
    have link' := link.step hf (by simp)
    have hw' : Lone (run s (t+1)) X Y (b ^^^ 2^cell (rel X Y (run s t).pos)) :=
      fun r hr => by simpa using link'.board r hr
    have h' : solid f (b ^^^ 2^cell (rel X Y (run s t).pos))
        (rel X Y (run s (t+1)).pos) (run s (t+1)).dir=true := by
      simp only [run_succ,step,link.read hf (by simp),rel_move]
      exact h.2
    rcases ih h' hw' ht' with hwin|hr
    · exact .inl hwin
    · exact .inr (hr.weaken (by omega))

#print axioms target_sound
#print axioms follow_sound
#print axioms finish

end LangtonsAnt.FreshPieces.Seven.Rendezvous
