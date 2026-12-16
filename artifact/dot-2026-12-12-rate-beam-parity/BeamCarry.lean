import BeamCross

/-!
# Carrying an active axis through an untagged finite comparison window
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam

open Span

def Active (v : View) (T q : Nat) :=
  ∃ d<2*q, newColumn v.s v.a v.b (T+d)=true

variable {v : View} {T q t R k d U : Nat}

theorem Fits.yaw (hf : Fits v T q R) : Fits v.yaw T q R := by
  intro t ht hu
  exact Bool.eq_iff_iff.mpr ((v.yaw_front _).trans
    ((Bool.eq_iff_iff.mp (hf t ht hu)).trans (v.yaw_front _).symm))

theorem Fits.forward (hf : Fits v T q R) (ht : T≤t) (hu : t+q*k≤R) (hq : 0<q) :
    lamp v (t+q*k)=lamp v t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc] at hu ⊢
    rw [hf _ (by omega) (by omega),ih (by omega)]

theorem Fits.carry (hf : Fits v T q R) (ht : T≤t) (hu : t+tick q k≤R) (hq : 0<q) :
    newColumn v.s v.a v.b (t+tick q k)=newColumn v.s v.a v.b t := by
  have hl : record v.s v.a v.b v.c v.d (t+tick q k)=record v.s v.a v.b v.c v.d t := by
    rw [show tick q k=q*(2*k) by unfold tick;rw [Nat.mul_comm 2 q,Nat.mul_assoc]] at hu ⊢
    exact hf.forward ht hu hq
  have he : tick q k%2=0 := by unfold tick;rw [Nat.mul_assoc,Nat.mul_mod_right]
  rw [(record_axes _ _ _ v.c v.d _).1,(record_axes _ _ _ v.c v.d t).1,hl,arrival_shift,ite_eq_left he]

theorem locate (hd : d<2*q) (ht : T≤U) :
    ∃ k, U≤T+d+tick q k ∧ T+d+tick q k<U+2*q := by
  let r := U-T+(2*q-1-d)
  have hm := Nat.mod_lt r (show 0<2*q by omega)
  have he := Nat.div_add_mod r (2*q)
  refine ⟨r/(2*q),?_⟩
  unfold tick
  have hh : T+d+r=U+2*q-1 := by unfold r;omega
  omega

theorem Fits.place (hf : Fits v T q R) (ht : T≤U) (hr : U+2*q≤R) (ha : Active v T q) :
    ∃ n, U≤n ∧ n<U+2*q ∧ newColumn v.s v.a v.b n=true := by
  obtain ⟨d,hd,he⟩ := ha
  obtain ⟨k,hk,hu⟩ := locate hd ht
  exact ⟨_,hk,hu,(hf.carry (by omega) (by omega) (by omega)).trans he⟩

end LangtonsAnt.FinitePassage.Pulse.Beam

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Fits.yaw
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Fits.forward
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Fits.carry
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.locate
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Fits.place
