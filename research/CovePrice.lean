import CovePassage
import SummitPrice

namespace LangtonsAnt.Oblique.Cove
open Twelve.Energy.Cove

def Valid : Prop :=
  ∃ n k rows target, Closed n k rows target ∧ 0 < n ∧ (rows 0).q=2 ∧
    (rows 0).z=0 ∧ (rows 0).top.testBit 0=true

theorem Valid.cut (ht : Valid) : Summit.Cut false 1 := by
  intro s U Y h0 hf ha hl hr he
  simp only [Bool.false_eq_true,ite_false] at hl hr
  obtain ⟨_,_,rows,_,hcheck,hn,hq,hz,hw⟩ := ht
  have hg : Zone s U (Y+1) (rows 0).q := by
    refine ⟨by omega,by omega,?_,?_⟩
    · intro i hx hu
      exact Brink.first_low (X:=U) (by omega) (fun p hp => hf p (by omega)) ha hx
        (fun j hj => hl j (by omega))
    · intro i hx
      have hh := Brink.high (X:=U+1) (t:=i) (by omega)
        (fun p hp => hf p (by omega)) ha (by omega) (fun j h => hr j (by omega))
      omega
  obtain ⟨j,hj⟩ := hcheck.embedded hn hz hw (by omega)
    (fun p hp => hf p (by omega)) (by omega) hg he
  obtain ⟨t,h⟩ := Subband.embedded_standard hj
  exact ⟨j+t,_,⟨.inl rfl,.inr rfl⟩,WidthTen.standard_of_suffix h⟩

theorem price {s : State} {T a b W : Nat} {L : Int}
    (ht : Valid) (h : Tube s T a b L W) (hb : 0 < b) (hab : b < a)
    (hf : FiniteSupport s.board) :
    16*b + (a-b) ≤ W + Nat.gcd (2*b) (a-b) := by
  simpa only [Nat.one_mul] using Summit.Cut.falling (Valid.cut ht) h hb hab hf

#print axioms Valid.cut
#print axioms price
end LangtonsAnt.Oblique.Cove
