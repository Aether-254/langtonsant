import SnowWindChord

/-!
# A clipped height potential for signed ray crossings

A positive crossing from height y pays 2R units. Up to height
2R, the shortfall 2R−y can occur only on one parity of heights:
horizontal departures have a fixed checkerboard color.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding

def axis (d : Direction) : Int :=
  match d with
  | .north | .south => 1
  | .east | .west => 0

def up (d : Direction) : Int := if d=.north then 1 else 0

def phase (z : Point) (d : Direction) := (z.1+z.2+axis d)%2

def clip (R : Nat) (z : Point) : Int :=
  if z.1<0 then min (max z.2 0) (2*(R:Int)) else 0

def miss (R : Nat) (a : Int) (z : Point) : Int :=
  if z.1= -1 ∧ 0<z.2 ∧ z.2<2*(R:Int) ∧ (z.2-1)%2=a then 2*(R:Int)-z.2 else 0

theorem axis_turn (d : Direction) (b : Bool) :
    axis (turn b d)+axis d=1 := by cases d <;> cases b <;> rfl

theorem axis_neg (d : Direction) : axis (neg d)=axis d := by cases d <;> rfl

theorem up_pair (d : Direction) : up d+up (neg d)=axis d := by cases d <;> rfl

theorem up_nonneg (d : Direction) : 0≤up d := by cases d <;> decide

theorem axis_range (d : Direction) : 0≤axis d ∧ axis d≤1 := by cases d <;> decide

theorem phase_step (z : Point) (d e : Direction) (ha : axis e+axis d=1) :
    phase (move z d) e=phase z d := by
  have h := axis_range d
  cases d <;> simp [phase,move,axis] at ha h ⊢ <;> omega

theorem clip_unit (R : Nat) (d : Direction) : clip R (unit d)=0 := by
  cases d <;> simp [clip,unit,move] <;> omega

theorem miss_nonneg (R : Nat) (a : Int) (p : Point) : 0≤miss R a p := by
  unfold miss;split <;> omega

set_option maxHeartbeats 800000 in
theorem flux (R : Nat) (z : Point) (d : Direction) :
    2*(R:Int)*cross z d+clip R (move z d) ≤
      clip R z+up d+miss R (phase z d) z := by
  obtain ⟨x,y⟩ := z
  have hn := miss_nonneg R (phase (x,y) d) (x,y)
  cases d with
  | north => simp [move,cross,clip,up] <;> (repeat' split) <;> omega
  | south => simp [move,cross,clip,up] <;> (repeat' split) <;> omega
  | east =>
    by_cases he : x= -1 ∧ 0<y
    · obtain ⟨rfl,hy⟩ := he
      have hc : cross (-1,y) .east=1 := by simp [cross,hy]
      have hl : clip R (-1,y)=min y (2*(R:Int)) := by
        simp [clip,Int.max_eq_left (Int.le_of_lt hy)]
      have hr : clip R (move (-1,y) .east)=0 := by simp [clip,move]
      rw [hc,hl,hr,Int.mul_one]
      by_cases ht : y<2*(R:Int)
      · have hp : phase (-1,y) .east=(y-1)%2 := by
          simp only [phase,axis];omega
        have hm : miss R (phase (-1,y) .east) (-1,y)=2*(R:Int)-y := by
          rw [hp]
          simp [miss,hy,ht]
        rw [hm,Int.min_eq_left (Int.le_of_lt ht)]
        have := up_nonneg .east
        omega
      · rw [Int.min_eq_right (by omega : 2*(R:Int)≤y)]
        have := up_nonneg .east
        omega
    · have hc : cross (x,y) .east=0 := by simp [cross,he]
      rw [hc,Int.mul_zero]
      have := up_nonneg .east
      simp only [move,clip]
      (repeat' split) <;> omega
  | west =>
    simp only [move,cross,clip,up]
    split <;> simp only [Int.mul_neg,Int.mul_one,Int.mul_zero,Int.zero_add]
    all_goals (repeat' split) <;> omega

theorem integral (R n : Nat) (z : Nat → Point) (e : Nat → Direction)
    (walk : ∀ i, z (i+1)=move (z i) (e i))
    (bend : ∀ i, axis (e (i+1))+axis (e i)=1) :
    2*(R:Int)*total n (fun i => cross (z i) (e i))+clip R (z n) ≤
      clip R (z 0)+total n (fun i => up (e i))+
        total n (fun i => miss R (phase (z 0) (e 0)) (z i)) := by
  have hp (i : Nat) : phase (z i) (e i)=phase (z 0) (e 0) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [walk,phase_step _ _ _ (bend i),ih]
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have hh := flux R (z n) (e n)
    rw [hp,←walk] at hh
    simp only [total,Int.mul_add]
    omega

#print axioms phase_step
#print axioms flux
#print axioms integral
end LangtonsAnt.Oblique.Clock.Snow.Winding
