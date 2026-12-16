import CleatPay

/-!
# At most one unpaired terminal gap

Deficits are paired left-to-right and the second gap of one
pair is never reused as the first gap of another. Counts in the
debit range over all observed gaps including every terminal one.
-/
namespace LangtonsAnt.Pigment.Cleat
open Palette Inlet Tack
open scoped Classical
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v w : Nat}

theorem score (z : Train f.toState r t o u p w)
    (b : 2*(radius f:Int)+3<Bight.level r o) :
    debit f r t o u p≤0 ∨
    ∃ j q, t≤j ∧ Span f r j u q p ∧ u<j+26 ∧ debit f r t o j q≤0 := by
  induction z with
  | start => left;unfold debit;omega
  | @step j q u p k before y rise ih =>
    have l := before.ends.2.2
    have s : Span f r j u q p := ⟨⟨before.ends.2.1,by omega⟩,y,rise⟩
    rcases ih with v|⟨i,x,h,g,m,a⟩
    · by_cases d : u<j+26
      · exact .inr ⟨j,q,order before,s,d,v⟩
      have c := one (o:=o) (t:=t) s
      exact .inl (by omega)
    exact .inl (Int.le_trans (pair g m h s) a)

theorem account (z : Train f.toState r t o u p w)
    (b : 2*(radius f:Int)+3<Bight.level r o) :
    debit f r t o u p≤0 ∨
    ∃ j q, t≤j ∧ Span f r j u q p ∧ u<j+26 ∧ debit f r t o u p≤residual (u-j) := by
  rcases score z b with h|⟨j,q,a,s,l,m⟩
  · exact .inl h
  have x := exact_last (o:=o) s a l
  exact .inr ⟨j,q,a,s,l,by omega⟩

theorem train (z : Train f.toState r t o u p w)
    (b : 2*(radius f:Int)+3<Bight.level r o) :
    13*(Bight.level r p-Bight.level r o)≤(u:Int)-t+paid f r t u+
      (if Ends f r t 10 u then 12 else 6) := by
  rcases account z b with v|⟨j,q,h,s,l,m⟩
  · unfold debit at v;split <;> omega
  unfold debit at m
  have d := finished (k:=10) s h
  rcases costs s l with ⟨j',e⟩|⟨j',e⟩
  · rw [ite_eq_left (d.mpr j')];omega
  rw [ite_eq_right (fun x => j' (d.mp x))];omega

#print axioms score
#print axioms account
#print axioms train
end LangtonsAnt.Pigment.Cleat
