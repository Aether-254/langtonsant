import SnowCompassEnds

/-!
# Splitting the arc at a maximum

If the final vertex is itself a maximum, use just the prefix.
Otherwise choose a maximum strictly above the two endpoints.
The prefix is half-turned to put its final chord in the lower
half-plane. The endpoint levels then cancel with the right sign.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Path
open Compass

variable (s : Path) {a b n : Nat}

def suffix (q : Nat) : Path where
  p := fun i => s.p (q+i)
  d := fun i => s.d (q+i)
  b := fun i => s.b (q+i)
  walk := fun i => by rw [←Nat.add_assoc,s.walk]
  bend := fun i => by rw [←Nat.add_assoc,s.bend]

theorem split_turns (a b : Nat) :
    s.turns (a+b+3)+weight (s.b (a+1)) =
      s.turns (a+2)+(s.suffix (a+1)).turns (b+2) := by
  have hp (k : Nat) :
      total (a+1+k) (fun i => weight (s.b i)) =
      total (a+1) (fun i => weight (s.b i))+
        total k (fun i => weight (s.b (a+1+i))) := by
    induction k with
    | zero => simp [total]
    | succ k ih =>
      rw [←Nat.add_assoc]
      change total (a+1+k) _+_ = _+(total k _+_)
      rw [ih,Int.add_assoc]
  have he := hp (b+2)
  rw [show a+1+(b+2)=a+b+3 by omega] at he
  change total (a+b+3) (fun i => weight (s.b i))+weight (s.b (a+1)) =
    total (a+1) (fun i => weight (s.b i))+weight (s.b (a+1))+
      total (b+2) (fun i => weight (s.b (a+1+i)))
  omega

theorem west_prefix (h : s.Simple (a+2))
    (hm : ∀ i, i≤a+1 → (s.p i).2≤(s.p (a+1)).2) (R : Nat) :
    rate R*s.turns (a+2)+level R (gap (s.p (a+1)) (s.p 0)) ≤
      (a:Int)+1+8*((R:Int)*(R:Int))-4*(R:Int)+
        rate R*(weight (s.b 0)+weight (s.b (a+1))+label (neg (s.d a))) := by
  have ht : ∀ i, i≤a+1 →
      ((s.rotated .south).p (a+1)).2≤((s.rotated .south).p i).2 := by
    intro i hi
    change -(s.p (a+1)).2≤ -(s.p i).2
    have := hm i hi
    omega
  have hz := (s.rotated .south).descent (s.rotate_simple h .south) ht R
  have he : (s.rotated .south).chord 0 (a+1)=gap (s.p (a+1)) (s.p 0) := by
    apply Prod.ext <;> simp [chord,rotated,rotatePoint,gap] <;> omega
  have hd : (s.rotated .south).d a=neg (s.d a) := by
    change rotateDir .south (s.d a)=_
    cases s.d a <;> rfl
  rw [he,hd] at hz
  exact hz

theorem pivot (a : Nat) (hm : (s.p (a+2)).2≤(s.p (a+1)).2) :
    label (neg (s.d a))≤label (s.d (a+1))+1 := by
  have hn : s.d (a+1)≠.north := by
    intro hd
    rw [s.walk (a+1),hd] at hm
    simp only [move] at hm
    omega
  have hs := s.alternate a
  cases he : s.d a <;> cases hd : s.d (a+1) <;>
    simp [he,hd,axis,neg,label] at hn hs ⊢

theorem middle (h : s.Simple (a+b+3))
    (hx : (s.p 0).1≤(s.p (a+b+2)).1)
    (hy : (s.p 0).2≤(s.p (a+b+2)).2)
    (ht : (s.p (a+b+2)).2<(s.p (a+1)).2)
    (hm : ∀ i, i≤a+b+2 → (s.p i).2≤(s.p (a+1)).2) (R : Nat) :
    rate R*s.turns (a+b+3)≤((a+b+2:Nat):Int)+4+8*(R:Int)+16*((R:Int)*(R:Int)) := by
  have hp : s.Simple (a+2) := fun i j hi hj => h i j hi (by omega)
  have hs : (s.suffix (a+1)).Simple (b+2) :=
    fun i j hi hj => h (a+1+i) (a+1+j) (by omega) (by omega)
  have hh : ∀ i, i≤b+1 →
      ((s.suffix (a+1)).p i).2≤((s.suffix (a+1)).p 0).2 :=
    fun i hi => hm (a+1+i) (by omega)
  have hp' := s.west_prefix hp (fun i hi => hm i (by omega)) R
  have hs' := (s.suffix (a+1)).ascent hs hh R
  have hh' : a+1+(b+1)=a+b+2 := by omega
  have hz : (s.suffix (a+1)).chord 0 (b+1)=gap (s.p (a+1)) (s.p (a+b+2)) := by
    change gap (s.p (a+1)) (s.p (a+1+(b+1)))=_
    rw [hh']
  rw [hz] at hs'
  change rate R*(s.suffix (a+1)).turns (b+2)≤
    level R (gap (s.p (a+1)) (s.p (a+b+2)))+(b:Int)+1+8*((R:Int)*(R:Int))-4*(R:Int)+
      rate R*(weight (s.b (a+1))+weight (s.b (a+1+(b+1)))-label (s.d (a+1))) at hs'
  rw [hh'] at hs'
  have hf := falls R (gap (s.p (a+1)) (s.p 0)) (gap (s.p (a+1)) (s.p (a+b+2)))
    (by simp only [gap];omega) (by simp only [gap];omega) (by simp only [gap];omega)
  have ha := s.pivot a (hm _ (by omega))
  have hcost :
      weight (s.b 0)+weight (s.b (a+1))+label (neg (s.d a))+
      (weight (s.b (a+1))+weight (s.b (a+b+2))-label (s.d (a+1)))≤
      4+weight (s.b (a+1)) := by
    have := weight_upper (s.b 0)
    have := weight_upper (s.b (a+1))
    have := weight_upper (s.b (a+b+2))
    omega
  have he := Int.mul_le_mul_of_nonneg_left hcost (rate_nonneg R)
  have hsum := congrArg (fun x => rate R*x) (s.split_turns a b)
  have hr : rate R=4*(R:Int)+1 := rfl
  simp only [Int.mul_add,Int.mul_sub] at he hsum hp' hs'
  omega

#print axioms split_turns
#print axioms west_prefix
#print axioms pivot
#print axioms middle
end LangtonsAnt.Oblique.Clock.Snow.Winding.Path

/-!
# Uniform signed inequality with an arbitrary integer radius

Rotate such that the chord joining the first and last query
lies in the closed northeast quadrant, then maximize height.
No arrival after the last query occurs in this argument.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Path
open Compass
variable (s : Path) {n : Nat}

theorem last_high (h : s.Simple (n+2))
    (hx : (s.p 0).1≤(s.p (n+1)).1)
    (hm : ∀ i, i≤n+1 → (s.p i).2≤(s.p (n+1)).2) (R : Nat) :
    rate R*s.turns (n+2)≤((n+1:Nat):Int)+4+8*(R:Int)+16*((R:Int)*(R:Int)) := by
  have hz := s.west_prefix h hm R
  have hl := outer R (gap (s.p (n+1)) (s.p 0)) (by simp only [gap];omega)
    (by simp only [gap];have := hm 0 (by omega);omega)
  have hg : weight (s.b 0)+weight (s.b (n+1))+label (neg (s.d n))≤5 := by
    have := weight_upper (s.b 0)
    have := weight_upper (s.b (n+1))
    have := label_range (neg (s.d n))
    omega
  have hh := Int.mul_le_mul_of_nonneg_left hg (rate_nonneg R)
  have := Int.mul_nonneg (Int.natCast_nonneg R) (Int.natCast_nonneg R)
  have hr : rate R=4*(R:Int)+1 := rfl
  omega

theorem roof (m : Nat) : ∃ q, q≤m ∧ ∀ i, i≤m → (s.p i).2≤(s.p q).2 := by
  induction m with
  | zero =>
    refine ⟨0,Nat.le_refl _,?_⟩
    intro i hi;rw [show i=0 by omega]
    exact Int.le_refl _
  | succ m ih =>
    obtain ⟨q,hq,hm⟩ := ih
    by_cases h : (s.p (m+1)).2≤(s.p q).2
    · refine ⟨q,by omega,?_⟩
      intro i hi
      by_cases ht : i≤m
      · exact hm i ht
      rwa [show i=m+1 by omega]
    · refine ⟨m+1,Nat.le_refl _,?_⟩
      intro i hi
      by_cases ht : i≤m
      · have := hm i ht
        omega
      rw [show i=m+1 by omega]
      exact Int.le_refl _

theorem aimed (h : s.Simple (n+2))
    (hx : (s.p 0).1≤(s.p (n+1)).1)
    (hy : (s.p 0).2≤(s.p (n+1)).2) (R : Nat) :
    rate R*s.turns (n+2)≤((n+1:Nat):Int)+4+8*(R:Int)+16*((R:Int)*(R:Int)) := by
  obtain ⟨q,hq,hm⟩ := s.roof (n+1)
  by_cases he : (s.p q).2≤(s.p (n+1)).2
  · exact s.last_high h hx (fun i hi => Int.le_trans (hm i hi) he) R
  have h₁ : 0<q := by
    by_cases hq' : q=0
    · rw [hq'] at he;contradiction
    omega
  have h₂ : q<n+1 := by
    by_cases hq' : q=n+1
    · rw [hq'] at he;omega
    omega
  obtain ⟨a,rfl⟩ : ∃ a, q=a+1 := ⟨q-1,by omega⟩
  obtain ⟨b,hb⟩ : ∃ b, n=a+b+1 := ⟨n-(a+1),by omega⟩
  subst n
  exact s.middle (a:=a) (b:=b) h hx hy (by exact Int.lt_of_not_ge he) hm R

theorem orient (p q : Point) : ∃ r : Direction,
    (rotatePoint r p).1≤(rotatePoint r q).1 ∧ (rotatePoint r p).2≤(rotatePoint r q).2 := by
  rcases Int.le_total p.1 q.1 with hx|hx <;>
    rcases Int.le_total p.2 q.2 with hy|hy
  · exact ⟨.north,hx,hy⟩
  · exact ⟨.west,Int.neg_le_neg hy,hx⟩
  · exact ⟨.east,hy,Int.neg_le_neg hx⟩
  · exact ⟨.south,Int.neg_le_neg hx,Int.neg_le_neg hy⟩

theorem compass (h : s.Simple (n+2)) (R : Nat) :
    rate R*s.turns (n+2)≤((n+1:Nat):Int)+4+8*(R:Int)+16*((R:Int)*(R:Int)) := by
  obtain ⟨r,hx,hy⟩ := orient (s.p 0) (s.p (n+1))
  exact (s.rotated r).aimed (s.rotate_simple h r) hx hy R

#print axioms last_high
#print axioms aimed
#print axioms compass
end LangtonsAnt.Oblique.Clock.Snow.Winding.Path

/-!
# A uniform quadratic envelope, including the critical time slope

Use R=floor((D+2)/8), which is a nearest integer to (D−2)/8.
The rounding contribution to the square is at most sixteen.
No claim of optimality is made for the additive constant.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Compass
open Survey
variable {N D : Nat} {s : State}

theorem round (h : ∀ R : Nat, rate R*(D:Int)≤(N:Int)+3+8*(R:Int)+16*((R:Int)*(R:Int))) :
    D*D≤4*N+24 := by
  let R := (D+2)/8
  let x := (D:Int)-2
  have low : -4≤8*(R:Int)-x := by unfold R x;omega
  have high : 8*(R:Int)-x≤4 := by unfold R x;omega
  have hs : (8*(R:Int)-x)*(8*(R:Int)-x)≤16 := by
    have hs := Int.mul_nonneg (show 0≤4-(8*(R:Int)-x) by omega)
        (show 0≤4+(8*(R:Int)-x) by omega)
    rw [Int.sub_mul,Int.mul_add,Int.mul_add] at hs
    omega
  rw [Int.sub_mul,Int.mul_sub (8*(R:Int)) (8*(R:Int)) x,Int.mul_sub x (8*(R:Int)) x,Int.mul_assoc 8,Int.mul_left_comm (R:Int) 8,
    Int.mul_assoc 8,Int.mul_left_comm x 8,Int.mul_comm x (R:Int)] at hs
  unfold x at hs
  rw [Int.mul_sub (R:Int),Int.sub_mul,Int.mul_sub,Int.mul_sub] at hs
  have he := h R
  rw [rate,Int.add_mul,Int.mul_assoc 4,Int.one_mul] at he
  omega

theorem unsigned (c : Path) (h : c.Simple N) (R : Nat) :
    rate R*((c.turns N).natAbs:Int)≤(N:Int)+3+8*(R:Int)+16*((R:Int)*(R:Int)) := by
  have hm := Int.mul_nonneg (Int.natCast_nonneg R) (Int.natCast_nonneg R)
  by_cases hn : N<2
  · have hd : (c.turns N).natAbs≤1 := by
      obtain rfl|rfl : N=0 ∨ N=1 := by omega
      · exact Nat.zero_le _
      · simp only [Path.turns,total,Int.zero_add]
        cases c.b 0 <;> decide
    have ht := Int.mul_le_mul_of_nonneg_left
      (show ((c.turns N).natAbs:Int)≤1 by omega) (rate_nonneg R)
    rw [Int.mul_one,rate] at ht
    rw [rate]
    omega
  obtain ⟨n,rfl⟩ : ∃ n, N=n+2 := ⟨N-2,by omega⟩
  by_cases hp : 0≤c.turns (n+2)
  · rw [show ((c.turns (n+2)).natAbs:Int)=c.turns (n+2) by omega]
    have := c.compass h R
    omega
  · rw [show ((c.turns (n+2)).natAbs:Int)=c.reflected.turns (n+2) by rw [c.opposite];omega]
    have := c.reflected.compass (c.reflect_simple h) R
    omega

theorem absolute (c : Path) (h : c.Simple N) :
    (c.turns N).natAbs*(c.turns N).natAbs≤4*N+24 :=
  round (unsigned c h)

theorem colors (hv : reach s N=N) :
    let D := (2*(white s N:Int)-(N:Int)).natAbs
    D*D≤4*N+24 := by
  have hh := absolute (orbit s) (simple hv)
  rw [score hv] at hh
  exact hh

def excess (f : FiniteState) (N : Nat) := N-2*f.black.length

theorem amount (f : FiniteState) (hv : reach f.toState N=N) :
    excess f N≤((orbit f.toState).turns N).natAbs := by
  have hc := charge (s:=f.toState) (ps:=f.black) (fun _ h => of_decide_eq_true h) N
  rw [score hv]
  unfold excess
  omega

theorem finite (f : FiniteState) (hv : reach f.toState N=N) :
    let E := excess f N
    E*E≤8*f.black.length+4*E+24 := by
  have hh := Nat.le_trans (Nat.mul_le_mul (amount f hv) (amount f hv))
    (absolute _ (simple hv))
  have hn : N≤2*f.black.length+excess f N := by unfold excess;omega
  dsimp only
  omega

theorem finite_linear (f : FiniteState) (hv : reach f.toState N=N) :
    4*excess f N ≤ 2*f.black.length+27 ∧ 8*excess f N ≤ 2*f.black.length+83 := by
  have h₁ := unsigned _ (simple hv) 1
  have h₂ := unsigned _ (simple hv) 2
  rw [rate] at h₁ h₂
  have hd := amount f hv
  have hn : N≤2*f.black.length+excess f N := by unfold excess;omega
  omega

theorem finite_square (f : FiniteState) (hv : reach f.toState N=N) :
    (excess f N-2)*(excess f N-2)≤8*f.black.length+28 := by
  let E := excess f N
  by_cases hd : E≤2
  · rw [show excess f N-2=0 by unfold E at hd;omega]
    omega
  have hh : E*E≤8*f.black.length+4*E+24 := finite f hv
  have he : (E-2+2)*(E-2+2)≤8*f.black.length+4*E+24 := by
    rwa [Nat.sub_add_cancel (by omega : 2≤E)]
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add] at he
  change (E-2)*(E-2)≤_
  omega

#print axioms round
#print axioms unsigned
#print axioms absolute
#print axioms colors
#print axioms finite
#print axioms finite_square
#print axioms finite_linear
end LangtonsAnt.Oblique.Clock.Snow.Winding.Compass
