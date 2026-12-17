import SnowStrait

/-!
# Arbitrarily late regular windows at every prescribed charge

The even line with M+1+B marks has spent exactly M+1 marks
at time 8M+13. Its window starting there realizes the contact
(n,G,D)=(8B+8,6B+6,B).
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Wake.Strait
open Ink Survey Shoal Ratchet Rail

variable {s : State} {T N M B : Nat}

theorem counted (hf : First s T) (hc : readColor s T=true) : marks s T 1=1 := by
  simp [marks,List.range_succ,fresh_iff.mpr hf,←hf.ink,hc]

private theorem spent (hv : reach s (8*M+13)=6*M+10)
    (hf : First s (8*M+12)) (hc : readColor s (8*M+12)=true) :
    M+1≤marks s 0 (8*M+13) := by
  have he : reach s (8*M+13)=reach s (8*M+12)+1 := discover hf
  have hp := Tiller.initial s (8*M+12)
  have hm := Tiller.split_marks s 0 (show 8*M+12≤8*M+13 by omega)
  rw [Nat.zero_add,show 8*M+13-(8*M+12)=1 by omega,counted hf hc] at hm
  omega

private theorem remainder (ht : 3≤8*M+13)
    (hr : Tiller.Regular s (8*M+13) (8*B+8))
    (hv : reach s (8*M+13)=6*M+10) (hm : M+1≤marks s 0 (8*M+13))
    (hl : reach s (8*(M+1+B)+13)=6*(M+1+B)+10)
    (he : marks s 0 (8*(M+1+B)+13)=M+1+B) :
    gain s (8*M+13) (8*B+8)=6*B+6 ∧ marks s (8*M+13) (8*B+8)=B := by
  have hx := Tiller.split_marks s 0 (show 8*M+13≤8*(M+1+B)+13 by omega)
  rw [Nat.zero_add,show 8*(M+1+B)+13-(8*M+13)=8*B+8 by omega] at hx
  have hg : gain s (8*M+13) (8*B+8)=6*B+6 := by
    unfold gain
    rw [show 8*M+13+(8*B+8)=8*(M+1+B)+13 by omega]
    omega
  have := Tiller.regular ht hr
  omega

theorem late (M B : Nat) :
    ∃ (f : FiniteState) (T : Nat), f.black.Nodup ∧ f.black.length=M+1+B ∧
      T=8*M+13 ∧ Tiller.Regular f.toState T (8*B+8) ∧
      gain f.toState T (8*B+8)=6*B+6 ∧ marks f.toState T (8*B+8)=B := by
  let k := M+1+B
  obtain ⟨hd,hb,hv,hm,_⟩ := Tiller.contacts k
  rw [Tiller.from_zero] at hv
  obtain ⟨_,hu,_,hf,hc⟩ := Cape.block (show M≤k by unfold k;omega)
  have hs := spent hu (fresh_iff.mp hf) (hc.mpr (by unfold k;omega))
  have hx : (run (evenLine k).toState 8).pos=(evenLine k).toState.pos :=
    (Cape.ready (Nat.zero_le k)).1.pose.1
  have hr : Tiller.Regular (evenLine k).toState (8*M+13) (8*B+8) :=
    Tiller.past_root (by omega) hx (by omega)
  exact ⟨evenLine k,_,hd,hb,rfl,hr,remainder (by omega) hr hu hs hv hm⟩

#print axioms counted
#print axioms late
end LangtonsAnt.Oblique.Clock.Snow.Wake.Strait
