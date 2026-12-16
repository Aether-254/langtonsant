import WakeCredit

/-!
# Two independent constraints on a short second record

If the suffix remains strictly below its initial height until index k,
then an entry at u<t+k+8 must return to the original point at u−2.
A horizontal distance bound rules that return out after a westward
excursion. The end of the excursion need not be a first arrival.
-/
namespace LangtonsAnt.Pigment.Wake
open Inlet Sluice Tack
open Buoy (place)
set_option maxHeartbeats 840000
variable {s : State} {f : FiniteState} {r : Direction} {o p q : Point} {j k t u : Nat}

def Below (s : State) (k : Nat) := ∀ i, 0<i → i<k → weight (run s i).pos<0

theorem start (s : State) : Below s 1 := fun _ _ _ => by omega

theorem Below.walk (d : Below s j) (x : (run s j).pos=p)
    (w : weight p+k≤(j:Int)) : Below s k := by
  intro i y h
  by_cases c : i<j
  · exact d i y c
  have g := rising (run s j) (i-j)
  rw [←run_add,show j+(i-j)=i by omega,x] at g
  omega

theorem Below.delay (a : Four s) (b : Below s j) : Yard.Delay s j := by
  intro i x
  by_cases u : i=0
  · rw [u,a.zero.atP];decide
  exact Int.lt_trans (b i (by omega) x) (by decide)

theorem credit (z : Span f r t u o p) :
    ∃ i, t≤i ∧ i+8≤u ∧ Bight.level r (run f.toState i).pos=Bight.level r o ∧
      (run f.toState i).pos=(run f.toState (u-2)).pos := by
  obtain ⟨n,rfl,e⟩ := fresh z.last z.high.high
  obtain ⟨i,b,x⟩ := e.entry_credit
  have h := earlier e x b
  have g : (run f.toState i).pos=place r p (-1,-1) := (here ..).mpr x
  have y : Bight.level r (run f.toState i).pos=Bight.level r o := by
    rw [g,Bight.shifted,z.rise,show weight (-1,-1)= -2 by rfl];omega
  refine ⟨i,?_,by omega,y,?_⟩
  · exact Nat.le_of_not_gt (fun l => (Int.ne_of_lt (z.first.site.past i l)) y)
  exact g.trans ((here r p f.toState (n+1) (-1,-1)).mpr e.back_two.1).symm

theorem at_origin (z : Span f r t u o p) (d : Below (viewed f.toState t r o) k)
    (l : u<t+k+8) : (run f.toState (u-2)).pos=o := by
  obtain ⟨i,b,h,y,x⟩ := credit z
  by_cases a : i=t
  · rw [←x,a,z.first.site.endAt]
  have w := d (i-t) (by omega) (by omega)
  rw [viewed,←run_add,show t+(i-t)=i by omega] at w
  rw [Inlet.offset r o f.toState i] at y
  omega

def tax (d : Direction) : Int := if d.horizontal then 1 else 0

theorem travel (s : State) (j : Nat) :
    2*(run s j).pos.1-tax (run s j).dir≤2*s.pos.1-tax s.dir+j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [←move_into s j,←turn_into s j]
    cases d : (run s j).dir <;> rw [d] at ih <;> cases readColor s j <;>
      simp only [move,turn,Direction.right,Direction.left,tax,Direction.horizontal,
        Bool.false_eq_true,↓reduceIte] at ih ⊢ <;> omega

theorem slow (z : Span f r t u o p) (d : Below (viewed f.toState t r o) 14)
    (x : Pin (viewed f.toState t r o) 10 q .west) (y : q.1= -5) :
    t+22≤u := by
  apply Nat.le_of_not_gt
  intro l
  have g := Yard.wait_for z (d.delay z.first.first)
  have h := at_origin z d (by omega)
  have v := travel (run (viewed f.toState t r o) 10) (u-2-(t+10))
  have a : (run (run (viewed f.toState t r o) 10) (u-2-(t+10))).pos=(0,0) := by
    rw [viewed,←run_add,←run_add,show t+(10+(u-2-(t+10)))=u-2 by omega,←Inlet.here]
    rw [h,Inlet.zero]
  rw [a,x.atP,y,x.face,show tax .west=1 by rfl] at v
  have w : tax (run (run (viewed f.toState t r o) 10) (u-2-(t+10))).dir≤1 := by
    unfold tax;split <;> omega
  simp only at v
  omega

#print axioms start
#print axioms Below.walk
#print axioms Below.delay
#print axioms credit
#print axioms at_origin
#print axioms travel
#print axioms slow
end LangtonsAnt.Pigment.Wake
