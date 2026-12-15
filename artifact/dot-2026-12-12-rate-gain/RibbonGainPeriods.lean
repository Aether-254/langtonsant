import RibbonGainShift

/-!
# Bringing a later pose period back to the witnessed block

A period not divisible by 104, if present anywhere on a tail,
can be reduced to one no longer than a local witness interval.
Neither equality of infinite boards nor a common chosen onset
is required.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain

open Signal

variable {s : State} {P Q u z : Nat} {v w : Point}

theorem pull (h : HighwayFrom s u P v) (hp : 0<P)
    (hw : HighwayFrom s z Q w) : HighwayFrom s u Q w := by
  induction z with
  | zero => exact fun n _ => hw n (by omega)
  | succ z ih =>
    by_cases hu : u≤z
    · apply ih
      intro n hn
      have he := hw (n+P) (by omega)
      rw [Nat.add_right_comm n P Q,(h (n+Q) (by omega)).1,(h n (by omega)).1,
        (h (n+Q) (by omega)).2,(h n (by omega)).2] at he
      have ha := Prod.mk.inj he.1
      exact ⟨Prod.ext (by dsimp at *;omega) (by dsimp at *;omega),he.2⟩
    exact fun n hn => hw n (by omega)

theorem difference (h : HighwayFrom s u P v) (hw : HighwayFrom s u Q w)
    (hu : P≤Q) : HighwayFrom s u (Q-P) (w.1-v.1,w.2-v.2) := by
  intro n hn
  have he := h (n+(Q-P)) (by omega)
  rw [Nat.add_assoc,Nat.sub_add_cancel hu,(hw n hn).1,(hw n hn).2] at he
  have ha := Prod.mk.inj he.1
  exact ⟨Prod.ext (by dsimp at *;omega) (by dsimp at *;omega),he.2.symm⟩

theorem reduce (h : HighwayFrom s u P v) (hp : 0<P)
    (hw : HighwayFrom s z Q w) (hn : ¬104∣Q) :
    ∃ R w', 0<R ∧ R≤P ∧ ¬104∣R ∧ HighwayFrom s u R w' := by
  by_cases hd : 104∣P
  · induction Q using Nat.strongRecOn generalizing z w with
    | ind Q ih =>
      have hh := pull h hp hw
      by_cases he : P<Q
      · have ht : ¬104∣Q-P := fun hq =>
          hn (by simpa [Nat.add_sub_of_le (Nat.le_of_lt he)] using Nat.dvd_add hd hq)
        exact ih (Q-P) (by omega) (difference h hh (Nat.le_of_lt he)) ht
      have hq : 0<Q := Nat.pos_of_ne_zero (fun hq => hn (hq ▸ Nat.dvd_zero 104))
      exact ⟨Q,w,hq,by omega,hn,hh⟩
  exact ⟨P,v,hp,Nat.le_refl _,hd,h⟩

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.pull
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.difference
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.reduce
