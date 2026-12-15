import DialWitness

/-!
# Pose, elapsed time and phase from any two placements

The clock is exact immediately, not only after the eventual cutoff.
The phase is counted from the standard reference heading east
(phase two of the certified word).
-/
namespace LangtonsAnt.Pigment.Dial
open Seal
set_option maxHeartbeats 0
variable {s : State} {i j : Fin 104} {m n : Nat} {r r' : Direction} {v w : Point}

theorem Witness.positions (a : Witness s n i r v) (k : Nat) :
    addPoint v (rotatePoint r (run s (n+k)).pos)=(run root (i.val+k)).pos ∧
    rotateDir r (run s (n+k)).dir=(run root (i.val+k)).dir := by
  obtain ⟨f,h⟩ := a
  obtain ⟨p,d,_⟩ := coupled h k
  rw [←lock f h,face,←run_add,←run_add,translate_run,rotate_run] at p d
  exact ⟨p,d⟩

theorem Witness.colors (a : Witness s n i r v) (k : Nat) :
    readColor s (n+k)=hue (i.val+k) := by
  obtain ⟨f,h⟩ := a
  have e := reads h k
  rw [←lock f h,translate_run,rotate_run,translate_readColor,rotate_readColor] at e
  unfold readColor at e ⊢
  rw [run_add]
  exact e

private theorem spin {a b d : Direction} (e : rotateDir a d=rotateDir b d) : a=b := by
  cases d <;> cases a <;> cases b <;> first | rfl | contradiction

theorem elapsed (a : Witness s n i r v) (b : Witness s m j r' w) (le : n≤m) :
    ∃ k, i.val+(m-n)=104*k+j.val := by
  have per (l : Nat) : hue (i.val+(m-n)+(104-j.val)+l)=hue l := by
    rw [show i.val+(m-n)+(104-j.val)+l=i.val+((m-n)+(104-j.val+l)) by omega,
      ←a.colors,show n+((m-n)+(104-j.val+l))=m+(104-j.val+l) by omega,b.colors]
    unfold hue certifiedColor
    rw [show (j.val+(104-j.val+l)+2)%104=(l+2)%104 by omega]
  have e := hue_minimal per
  exact ⟨(i.val+(m-n))/104,by omega⟩

theorem clock (a : Witness s n i r v) (b : Witness s m j r' w) (le : n≤m) :
    ∃ k : Nat, m+i.val=n+j.val+104*k ∧ r'=r ∧ w=(v.1-2*(k:Int),v.2+2*(k:Int)) := by
  obtain ⟨k,ek⟩ := elapsed a b le
  obtain ⟨p,d⟩ := a.positions (m-n)
  obtain ⟨q,t⟩ := b.positions 0
  obtain ⟨late,pos⟩ := root_track.blocks k
  rw [root_start] at pos
  obtain ⟨x,y⟩ := late.follows j.val
  rw [pos] at x
  rw [show n+(m-n)=m by omega,ek,run_add,x] at p
  rw [show n+(m-n)=m by omega,ek,run_add,y] at d
  rw [Nat.add_zero,Nat.add_zero,(placed root_track root_start _).1] at q
  rw [Nat.add_zero,Nat.add_zero,(placed root_track root_start _).2] at t
  have same : r'=r := spin (t.trans d.symm)
  refine ⟨k,by omega,same,?_⟩
  rw [same] at q
  rw [Prod.ext_iff] at p q
  simp only [addPoint] at p q
  apply Prod.ext <;> simp only <;> omega

theorem unique (a : Witness s n i r v) (b : Witness s n j r' w) :
    j=i ∧ r'=r ∧ w=v := by
  obtain ⟨k,e,same,z⟩ := clock a b (Nat.le_refl _)
  rw [show k=0 by omega] at z
  exact ⟨Fin.ext (by omega),same,by simpa using z⟩

theorem times (a : Witness s n i r v) (b : Witness s m j r' w) :
    (m:Int)-n=52*(v.1-w.1)+j.val-i.val ∧
    (m:Int)-n=52*(w.2-v.2)+j.val-i.val := by
  by_cases le : n≤m
  · obtain ⟨k,e,_,z⟩ := clock a b le
    rw [z]
    simp only;omega
  obtain ⟨k,e,_,z⟩ := clock b a (by omega)
  rw [z]
  simp only;omega

#print axioms Witness.positions
#print axioms Witness.colors
#print axioms clock
#print axioms unique
#print axioms times
end LangtonsAnt.Pigment.Dial
