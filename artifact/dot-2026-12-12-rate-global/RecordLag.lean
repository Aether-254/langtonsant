import RecordDifference

/-!
# One finite lag works on every interval of one trajectory

At a fixed block length L, use the period of the earliest locally
witnessed L-block (lag 1 if none exists). The choice is independent
of the rectangle and of the interval to analyze. After any local
witness, all future records persist at every multiple of this lag.
-/
namespace LangtonsAnt.FinitePassage.Span
open EastExcursionReplay Signal

variable {s : State} {a b c d : Int} {L P Q D : Nat}

structure ScaleLag (s : State) (L P : Nat) : Prop where
  pos : 0<P
  le : P≤L
  available : ∀ T, Witnessed (run s T) L → ∃ u v, u+P≤T+L ∧ HighwayFrom s u P v

theorem scale_lag (s : State) (hL : 0<L) : ∃ P, ScaleLag s L P := by
  by_cases hw : ∃ T, Witnessed (run s T) L
  · obtain ⟨T,hT⟩ := hw
    obtain ⟨t,_,ht,hm⟩ := least_witness (fun i => Witnessed (run s i) L) T hT
    obtain ⟨u,P,v,hu,hp,hk,hh,_⟩ := period_inside ht
    refine ⟨P,hp,by omega,?_⟩
    intro i hi
    have hti : t≤i := Nat.le_of_not_lt (fun h => hm i h hi)
    exact ⟨u,v,by omega,hh⟩
  exact ⟨1,by decide,hL,fun T h => (hw ⟨T,h⟩).elim⟩

theorem ScaleLag.no_loss (hp : ScaleLag s L P) (hq : P∣Q) {T : Nat}
    (hw : Witnessed (run s T) L) (a b c d : Int) :
    ∀ t≥T+L, loss (record s a b c d) Q t=false := by
  obtain ⟨u,v,hu,hh⟩ := hp.available T hw
  intro t ht
  unfold loss
  cases h : record s a b c d t with
  | false => rfl
  | true => rw [record_persist_multiple hh hp.pos (by omega) h hq];rfl

theorem ScaleLag.loss_bound (hp : ScaleLag s L P) (hq : P∣Q)
    (h : InkRectangle s a b c d) (hD : 2*D≤recordCharge L) (T n : Nat) :
    D*count (loss (record s a b c d) Q) T n ≤ n+D*L := by
  induction n using Nat.strongRecOn generalizing T with
  | ind n ih =>
    have hl : 0<L := Nat.lt_of_lt_of_le hp.pos hp.le
    by_cases hn : n≤L
    · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (count_le _ _ _) hn))
        (Nat.le_add_left _ _)
    rw [show n=L+(n-L) by omega,count_add,Nat.mul_add]
    by_cases hw : Witnessed (run s T) L
    · rw [absent (hp.no_loss hq hw _ _ _ _),Nat.mul_zero,Nat.add_zero]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (count_le _ _ _)) (Nat.le_add_left _ _)
    have hb : D*count (loss (record s a b c d) Q) T L≤L :=
      Nat.le_trans (Nat.mul_le_mul_left _ (loss_le _ _ _ _)) (local_event_scale h hw hD)
    have hh := ih (n-L) (by omega) (T+L)
    omega

theorem ScaleLag.change_bound (hp : ScaleLag s L P) (hq : P∣Q)
    (h : InkRectangle s a b c d) (hD : 2*D≤recordCharge L) (T n : Nat) :
    D*count (change (record s a b c d) Q) T n ≤ 2*n+D*(Q+2*L) := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (change_le _ _ _ _))
  have hm := hp.loss_bound hq h hD T n
  rw [Nat.mul_add,Nat.mul_left_comm D 2,Nat.mul_add D Q,Nat.mul_left_comm D 2]
  omega

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.scale_lag
#print axioms LangtonsAnt.FinitePassage.Span.ScaleLag.no_loss
#print axioms LangtonsAnt.FinitePassage.Span.ScaleLag.loss_bound
#print axioms LangtonsAnt.FinitePassage.Span.ScaleLag.change_bound
