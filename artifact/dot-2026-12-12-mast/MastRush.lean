import MastPivot

/-!
# Ruling out late level contacts on an eastward run

The final pivot is at (a,−a) at local step 20. With a saturated
horizontal travel bound and a white lower neighbor at step 19,
the upper boundary is unreachable in the preceding window.
-/
namespace LangtonsAnt.Pigment.Mast
open Inlet Tack
open Wake (tax)
set_option maxHeartbeats 770000
variable {s : State} {a : Int} {k i : Nat} {q : Point}

def Line (s : State) (a : Int) (k : Nat) :=
  ∀ i, k≤i → 2*(run s i).pos.1-tax (run s i).dir≤2*a+i-21

theorem line (x : Pin s k q .west) (h : 2*q.1+20≤2*a+k) : Line s a k := by
  intro i b
  have w := Wake.travel (run s k) (i-k)
  rw [←run_add,show k+(i-k)=i by omega,x.atP,x.face,show tax .west=1 by rfl] at w
  omega

theorem fall (s : State) (j : Nat) :
    -2*(run s j).pos.2+tax (run s j).dir≤ -2*s.pos.2+tax s.dir+j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [←move_into s j,←turn_into s j]
    cases d : (run s j).dir <;> rw [d] at ih <;> cases readColor s j <;>
      simp only [move,turn,Direction.right,Direction.left,tax,Direction.horizontal,
        Bool.false_eq_true,↓reduceIte] at ih ⊢ <;> omega

theorem Line.before (x : Line s a k) (l : k≤i) (u : i≤17) :
    (run s i).pos.1<a-1 := by
  have h := x i l
  have b : tax (run s i).dir≤1 := by unfold tax;split <;> omega
  omega

theorem Line.clear (x : Line s a k) (e : Anchor s) (p : (run s 20).pos.1=a)
    (w : (run s 19).board (a-1,-a)=false) (l : k≤i) (u : i<20) :
    weight (run s i).pos<0 := by
  have y := e.level
  unfold weight at y
  have h := move_into s 19
  have t : 19+1=20 := rfl
  rw [t,e.face] at h
  have last : (run s 20).pos=(a,-a) := by apply Prod.ext <;> simp only <;> omega
  rw [last] at h
  have f : (run s 19).pos=(a-1,-a) := by
    simp only [move,Prod.mk.injEq] at h
    apply Prod.ext <;> simp only <;> omega
  by_cases m : i=19
  · rw [m,f];unfold weight;omega
  have b := turn_into s 19
  rw [t,e.face,readColor,f,w] at b
  have north : ∀ d, turn false d=.east → d=.north := by intro d;cases d <;> decide
  have d := north _ b
  have q := move_into s 18
  rw [show 18+1=19 by rfl,d,f] at q
  have z : (run s 18).pos.2= -a-1 := by simp only [move,Prod.mk.injEq] at q;omega
  have s₁ := fall (run s i) (18-i)
  rw [←run_add,show i+(18-i)=18 by omega,z] at s₁
  have lo : 0≤tax (run s 18).dir := by unfold tax;split <;> omega
  have hi : tax (run s i).dir≤1 := by unfold tax;split <;> omega
  have g := x i l
  unfold weight
  omega

#print axioms line
#print axioms fall
#print axioms Line.before
#print axioms Line.clear
end LangtonsAnt.Pigment.Mast
