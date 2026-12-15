import ObliqueTube

import EastExcursionTrace

import ObliqueOrientation

import HighwayChecker



/-!
# Quantitative stability of a violated transverse inequality

Let (a,b) be a fitted normal, (p,q) the target. If the latter
fails on a single integer displacement, then the determinant of
the normals has a positive lower bound relative to both coefficients.
All quantities here are integers; no compactness axiom or real arithmetic.
-/
namespace LangtonsAnt.Oblique.Chord

def mag (x : Int) : Int := x.natAbs

theorem mag_mul (x y : Int) : mag (x*y)=mag x*mag y := by
  simp only [mag,Int.natAbs_mul,Int.natCast_mul]

theorem mag_sub (x y : Int) : mag (x-y)≤mag x+mag y := by
  have := Int.natAbs_sub_le x y
  unfold mag
  omega

theorem mag_add (x y : Int) : mag (x+y)≤mag x+mag y := by
  have := Int.natAbs_add_le x y
  unfold mag
  omega

theorem mag_ge (x : Int) : x≤mag x := Int.le_natAbs

theorem mag_of_nonneg {x : Int} (h : 0≤x) : mag x=x := by unfold mag; omega

theorem mag_neg (x : Int) : mag (-x) = mag x := by unfold mag; omega

theorem mag_mul_right {x : Int} (hx : 0≤x) (y : Int) :
    mag (x*y)=x*mag y := by rw [mag_mul,mag_of_nonneg hx]

theorem mag_nonneg (x : Int) : 0≤mag x := by unfold mag; omega

variable {a b p q α β x y : Int}

theorem off_line (ha : 0<a) (hp : 0<p) (hα : 0≤α) (hβ : 0≤β)
    (hs : β*(a*x+b*y)≤α*min a b)
    (hb : α*min p q < β*(p*x+q*y)) :
    a≤(α+β*mag y)*mag (a*q-b*p) := by
  let D := a*q-b*p
  have hm : p*min a b ≤ a*min p q + mag D := by
    by_cases h : p≤q
    · rw [Int.min_eq_left h]
      have := Int.mul_le_mul_of_nonneg_left
        (show min a b≤a by omega) (Int.le_of_lt hp)
      rw [Int.mul_comm p a] at this
      have := mag_nonneg D
      omega
    · rw [Int.min_eq_right (by omega : q≤p)]
      have ht := Int.mul_le_mul_of_nonneg_left
        (show min a b≤b by omega) (Int.le_of_lt hp)
      rw [Int.mul_comm p b] at ht
      unfold D mag
      omega
  have he : a*(β*(p*x+q*y))=p*(β*(a*x+b*y))+β*(D*y) := by
    rw [Int.mul_left_comm a β,Int.mul_left_comm p β,←Int.mul_add β]
    apply congrArg (β*·)
    unfold D
    rw [Int.mul_add,Int.mul_add,Int.sub_mul,Int.mul_left_comm a p,
      Int.mul_comm b p,Int.mul_assoc p b,Int.mul_assoc a q]
    omega
  have hd := Int.mul_le_mul_of_nonneg_left (mag_ge (D*y)) hβ
  rw [mag_mul,Int.mul_comm (mag D),←Int.mul_assoc β (mag y)] at hd
  have hu := Int.mul_le_mul_of_nonneg_left hs (Int.le_of_lt hp)
  rw [Int.mul_left_comm p α] at hu
  have hv := Int.mul_le_mul_of_nonneg_left hm hα
  rw [Int.mul_add α,Int.mul_left_comm α a] at hv
  have hl := Int.mul_le_mul_of_nonneg_left
    (show α*min p q+1≤β*(p*x+q*y) by omega) (Int.le_of_lt ha)
  rw [Int.mul_add a,Int.mul_one,he] at hl
  change a≤(α+β*mag y)*mag D
  rw [Int.add_mul]
  omega

def price (α β x y : Int) := α+β*(mag x+mag y)

theorem costly (ha : 0<a) (hb : 0<b) (hp : 0<p) (hq : 0<q)
    (hα : 0≤α) (hβ : 0≤β)
    (hs : β*(a*x+b*y)≤α*min a b)
    (hv : α*min p q < β*(p*x+q*y)) :
    max a b ≤ price α β x y * mag (a*q-b*p) := by
  have hl := off_line ha hp hα hβ hs hv
  have hr := off_line (a:=b) (b:=a) (x:=y) (y:=x) hb (p:=q) (q:=p) hq hα hβ
    (by rw [Int.add_comm,Int.min_comm]; exact hs)
    (by rw [Int.add_comm,Int.min_comm]; exact hv)
  rw [show b*p-a*q=-(a*q-b*p) by omega, mag_neg] at hr
  have h₁ := Int.mul_nonneg (Int.mul_nonneg hβ (mag_nonneg x)) (mag_nonneg (a*q-b*p))
  have h₂ := Int.mul_nonneg (Int.mul_nonneg hβ (mag_nonneg y)) (mag_nonneg (a*q-b*p))
  unfold price
  rw [Int.mul_add]
  rw [Int.add_mul] at hl hr
  rw [Int.add_mul,Int.add_mul (β*mag x)]
  omega

theorem price_nonneg (hα : 0≤α) (hβ : 0≤β) (x y : Int) :
    0≤price α β x y := by
  have hx := mag_nonneg x
  have hy := mag_nonneg y
  exact Int.add_nonneg hα (Int.mul_nonneg hβ (by omega))

/-- Width of one pair plus one translated third point. -/
theorem distance {d k : Int} (ha : 0<a) (hb : 0<b)
    (hα : 0≤α) (hβ : 0<β) (hk : 0≤k)
    (hs : β*mag (a*x+b*y+k*d)≤α*min a b) :
    k*mag d ≤ price α β x y * max a b := by
  have hz := mag_sub (a*x+b*y+k*d) (a*x+b*y)
  rw [show a*x+b*y+k*d-(a*x+b*y)=k*d by omega,mag_mul_right hk] at hz
  have h₀ := mag_add (a*x) (b*y)
  rw [mag_mul_right (Int.le_of_lt ha),mag_mul_right (Int.le_of_lt hb)] at h₀
  have h₁ := Int.mul_le_mul_of_nonneg_right (show a≤max a b by omega) (mag_nonneg x)
  have h₂ := Int.mul_le_mul_of_nonneg_right (show b≤max a b by omega) (mag_nonneg y)
  have h₃ := Int.mul_le_mul_of_nonneg_right (show 1≤β by omega) (mag_nonneg (a*x+b*y+k*d))
  rw [Int.one_mul] at h₃
  have h₄ := Int.mul_le_mul_of_nonneg_left (show min a b≤max a b by omega) hα
  have h₅ := Int.mul_le_mul_of_nonneg_right (show 1≤β by omega)
    (Int.mul_nonneg (show 0≤max a b by omega) (show 0≤mag x+mag y from
      Int.add_nonneg (mag_nonneg x) (mag_nonneg y)))
  rw [Int.one_mul,Int.mul_add] at h₅
  unfold price
  rw [Int.add_mul,Int.mul_assoc β,Int.mul_comm (mag x+mag y),Int.mul_add (max a b)]
  omega

theorem forced {r w d k : Int} (ha : 0<a) (hb : 0<b) (hp : 0<p) (hq : 0<q)
    (hα : 0≤α) (hβ : 0<β) (hm : mag d=mag (a*q-b*p))
    (hk : price α β r w * price α β x y < k)
    (hs : β*(a*x+b*y)≤α*min a b)
    (ht : β*mag (a*r+b*w+k*d)≤α*min a b) :
    β*(p*x+q*y)≤α*min p q := by
  have h₁ := price_nonneg hα (Int.le_of_lt hβ) r w
  have h₂ := price_nonneg hα (Int.le_of_lt hβ) x y
  have h₃ := Int.mul_nonneg h₁ h₂
  have hu := distance ha hb hα hβ (by omega) ht
  rw [hm] at hu
  by_cases hv : α*min p q < β*(p*x+q*y)
  · have hc := costly ha hb hp hq hα (Int.le_of_lt hβ) hs hv
    have hd : 0<mag (a*q-b*p) := by
      have hh := mag_nonneg (a*q-b*p)
      by_cases h : mag (a*q-b*p)=0
      · rw [h,Int.mul_zero] at hc;omega
      · omega
    have hm' := Int.mul_le_mul_of_nonneg_left hc h₁
    rw [←Int.mul_assoc] at hm'
    have := Int.mul_lt_mul_of_pos_right hk hd
    omega
  · omega

#print axioms off_line
#print axioms costly
#print axioms distance
#print axioms forced
end LangtonsAnt.Oblique.Chord

/-!
# Three samples determine exact strip width

The normal, intercept and scale may depend on the three samples.
Positive normal means both coefficients are positive. No assumed
translation, rationality of a limiting direction, or known starting
heading is part of the three-point condition.
-/

namespace LangtonsAnt.Oblique.Chord

def Inside (a b W : Nat) (B : Int) (p : Point) : Prop :=
  B ≤ linear a b p ∧ linear a b p ≤ B+W

def Fit (α β : Nat) (u v w : Point) : Prop :=
  ∃ a b W : Nat, ∃ B : Int, 0<a ∧ 0<b ∧ β*W≤α*min a b ∧
    Inside a b W B u ∧ Inside a b W B v ∧ Inside a b W B w

def Samples (s : State) (T α β : Nat) : Prop :=
  ∀ i j k, T≤i → T≤j → T≤k → Fit α β (run s i).pos (run s j).pos (run s k).pos

def Prefixes (s : State) (T α β : Nat) : Prop :=
  ∀ N : Nat, ∃ a b W : Nat, ∃ B : Int, 0<a ∧ 0<b ∧ β*W≤α*min a b ∧
    ∀ i, T≤i → i≤N → Inside a b W B (run s i).pos

def Exact (s : State) (T α β : Nat) : Prop :=
  ∃ a b W : Nat, ∃ B : Int, 0<a ∧ 0<b ∧ β*W≤α*min a b ∧ Tube s T a b B W

variable {s : State} {T α β i j P t a b W : Nat} {u v : Point} {m n B : Int}

theorem Exact.prefixes (h : Exact s T α β) : Prefixes s T α β := by
  obtain ⟨p,q,r,L,hp,hq,hr,h⟩ := h
  exact fun _ => ⟨p,q,r,L,hp,hq,hr,fun i hi _ => h i hi⟩

theorem Prefixes.samples (h : Prefixes s T α β) : Samples s T α β := by
  intro i j k hi hj hk
  obtain ⟨p,q,r,L,hp,hq,hr,h⟩ := h (i+j+k)
  exact ⟨p,q,r,L,hp,hq,hr,h i hi (by omega),h j hj (by omega),h k hk (by omega)⟩

theorem diff_bound (hu : Inside a b W B u) (hv : Inside a b W B v)
    (hw : β*W≤α*min a b) :
    (β:Int)*mag (linear a b v-linear a b u) ≤ α*min (a:Int) (b:Int) := by
  have hd : mag (linear a b v-linear a b u)≤W := by unfold Inside at hu hv; unfold mag; omega
  have hl := Int.mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg β)
  have hh := Int.ofNat_le.mpr hw
  rw [Int.natCast_mul,Int.natCast_mul,show ((min a b:Nat):Int)=min (a:Int) (b:Int) by omega] at hh
  omega

theorem diff_iff (hβ : 0<β) {z : Int} {d : Nat} :
    (β:Int)*z≤d ↔ z≤(d/β:Nat) := by
  by_cases hz : z<0
  · have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg β) (Int.le_of_lt hz)
    exact ⟨fun _ => Int.le_trans (Int.le_of_lt hz) (Int.natCast_nonneg (d/β)),
      fun _ => Int.le_trans this (Int.natCast_nonneg _)⟩
  have h : (β:Int)*z≤d ↔ β*z.toNat≤d := by
    rw [←Int.ofNat_le,Int.natCast_mul,Int.toNat_of_nonneg (by omega : 0≤z)]
  rw [h,Nat.mul_comm,←Nat.le_div_iff_mul_le hβ]
  omega

theorem diff_linear (a b : Nat) (u v : Point) :
    linear a b v-linear a b u=(a:Int)*(v.1-u.1)+(b:Int)*(v.2-u.2) := by
  simp only [linear,Int.mul_sub];omega

/-- Two-sample subcondition, using a repeated point, already
forces the common cone needed for finite-support recurrence. -/
theorem Samples.cone (h : Samples s T α β) (hβ : 0<β) : Cone (run s T) 0 (α/β) := by
  intro p q hp hq hn
  obtain ⟨i,rfl⟩ := hp
  obtain ⟨j,rfl⟩ := hq
  obtain ⟨a,b,W,B,ha,hb,hw,hu,hv,_⟩ := h (T+i) (T+j) (T+i) (by omega) (by omega) (by omega)
  rw [run_add] at hu hv
  have hr := cost_le_linear (k:=min a b) (r:=0) (by omega : min a b*(0+1)≤a)
    (by omega : min a b≤b) hn
  let x := cost 0 (run (run s T) j).pos - cost 0 (run (run s T) i).pos
  have hx : ((min a b:Nat):Int)*x≤W := by unfold x;unfold Inside at hu hv;omega
  have hi := Int.mul_le_mul_of_nonneg_left hx (Int.natCast_nonneg β)
  have hh := Int.ofNat_le.mpr hw
  rw [Int.natCast_mul,Int.natCast_mul,Int.mul_comm (α:Int)] at hh
  rw [Int.mul_left_comm] at hi
  have ht : (β:Int)*x≤α := Int.le_of_mul_le_mul_left (Int.le_trans hi hh) (by omega)
  have := (diff_iff hβ).mp ht
  unfold x at this
  omega

/-- A finite timestamp computed from the first pair and the base
of a known translation. No asymptotic quantifier occurs here. -/
def reach (α β : Nat) (u v w : Point) : Nat :=
  (price α β (w.1-u.1) (w.2-u.2) * price α β (v.1-u.1) (v.2-u.2)).toNat + 1

theorem transverse (ho : Opposite m n) (a b : Nat) :
    mag (linear a b (m,n)) =
      mag ((a:Int)*m.natAbs-(b:Int)*n.natAbs) := by
  change mag ((a:Int)*m+(b:Int)*n) = _
  rcases ho with ⟨hm,hn⟩ | ⟨hm,hn⟩
  · rw [show (m.natAbs:Int)=m by omega,show (n.natAbs:Int)= -n by omega,Int.mul_neg]
    congr 1
    omega
  · rw [show (m.natAbs:Int)= -m by omega,show (n.natAbs:Int)=n by omega,Int.mul_neg]
    rw [←mag_neg ((a:Int)*m+(b:Int)*n)]
    congr 1
    omega

theorem fixed_pair_after {k : Nat} (hβ : 0<β) (ho : Opposite m n) (hh : HighwayFrom s t P (m,n))
    (hk : reach α β u v (run s t).pos ≤ k)
    (h : Fit α β u v (run s (t+P*k)).pos) :
    linear n.natAbs m.natAbs v ≤ linear n.natAbs m.natAbs u + (α*min n.natAbs m.natAbs/β:Nat) := by
  obtain ⟨a,b,W,B,ha,hb,hw,hu,hv,hf⟩ := h
  have hd := Int.mul_le_mul_of_nonneg_left (mag_ge (linear a b v-linear a b u))
    (Int.natCast_nonneg β)
  have hc := Int.le_trans hd (diff_bound hu hv hw)
  rw [diff_linear] at hc
  have hx := diff_bound hu hf hw
  rw [linear_blocks hh,show ∀ x y z : Int,x+y-z=x-z+y from fun x y z => by omega,
    diff_linear] at hx
  have hq := forced (p:=(n.natAbs:Int)) (q:=(m.natAbs:Int)) (k:=(k:Int))
    (by omega : 0<(a:Int)) (by omega : 0<(b:Int))
    (by unfold Opposite at ho; omega) (by unfold Opposite at ho; omega)
    (Int.natCast_nonneg α) (by omega : 0<(β:Int))
    (transverse ho a b) (by unfold reach at hk;omega) hc hx
  rw [←diff_linear,←show ((min n.natAbs m.natAbs:Nat):Int)=min (n.natAbs:Int) (m.natAbs:Int)
      by omega,←Int.natCast_mul] at hq
  have := (diff_iff hβ).mp hq
  omega

theorem fixed_pair (hβ : 0<β) (ho : Opposite m n) (hh : HighwayFrom s t P (m,n))
    (h : Fit α β u v (run s (t+P*reach α β u v (run s t).pos)).pos) :
    linear n.natAbs m.natAbs v ≤ linear n.natAbs m.natAbs u + (α*min n.natAbs m.natAbs/β:Nat) :=
  fixed_pair_after hβ ho hh (Nat.le_refl _) h

theorem interval {f : Nat → Int}
    (h : ∀ i j, T≤i → T≤j → f j ≤ f i + W) :
    ∃ B : Int, ∀ i, T≤i → B≤f i ∧ f i≤B+W := by
  let L := f T-W
  obtain ⟨k,_,⟨i,hi,he⟩,hm⟩ := EastExcursionReplay.least_witness
    (fun z => ∃ j, T≤j ∧ f j=L+z) W ⟨T,Nat.le_refl T,by unfold L;omega⟩
  refine ⟨f i,fun j hj => ⟨?_,h i j hi hj⟩⟩
  have h₀ : L≤f j := by have := h j T hj (Nat.le_refl _);unfold L;omega
  by_cases hv : f j<f i
  · exact (hm (f j-L).toNat (by omega) ⟨j,hj,by omega⟩).elim
  · omega

theorem Samples.normal (h : Samples s T α β) (hβ : 0<β) (ho : Opposite m n)
    (hh : HighwayFrom s t P (m,n)) :
    ∃ B : Int, Tube s T n.natAbs m.natAbs B (α*min n.natAbs m.natAbs/β) := by
  apply interval (f:=fun i => linear n.natAbs m.natAbs (run s i).pos)
  intro i j hi hj
  have ht : HighwayFrom s (t+T) P (m,n) := fun d hd => hh d (by omega)
  exact fixed_pair hβ ho ht (h _ _ _ hi hj (by omega))

theorem Samples.exact (h : Samples s T α β) (hβ : 0<β) (hf : FiniteSupport s.board) :
    Exact s T α β := by
  obtain ⟨t,P,m,n,_,ho,_,_,hh,_⟩ := effective_tail (h.cone hβ) hf
  obtain ⟨B,hB⟩ := h.normal hβ ho hh
  exact ⟨n.natAbs,m.natAbs,_,B,by unfold Opposite at ho;omega,by unfold Opposite at ho;omega,
    Nat.mul_div_le _ _,hB⟩

theorem samples_iff (hβ : 0<β) (hf : FiniteSupport s.board) :
    Samples s T α β ↔ Exact s T α β :=
  ⟨fun h => h.exact hβ hf,fun h => h.prefixes.samples⟩

theorem prefixes_iff (hβ : 0<β) (hf : FiniteSupport s.board) :
    Prefixes s T α β ↔ Exact s T α β :=
  ⟨fun h => h.samples.exact hβ hf,Exact.prefixes⟩

#print axioms Samples.cone
#print axioms fixed_pair
#print axioms Samples.normal
#print axioms samples_iff
#print axioms prefixes_iff
end LangtonsAnt.Oblique.Chord

/-!
# Constant-size rational strip fitting for a triple

For a fixed order of the two coefficients, write the larger
coefficient first and take their ratio. Each ordered displacement
requires a single linear inequality in that ratio. Starting at one,
whenever the current value fails a row the only possible improvement
is to move to that row's endpoint. After the six rows a final pass
validates all constraints. Neither step enumerates coefficient sizes.
-/
namespace LangtonsAnt.Oblique.Chord.Fitter

abbrev Vec := Int × Int

def Valid (a : Vec) : Prop := 0<a.2 ∧ a.2≤a.1

def Le (a b : Vec) : Prop := a.1*b.2 ≤ b.1*a.2

def Meets (r a : Vec) : Prop := r.1*a.1 ≤ r.2*a.2

def Covers (xs : List Vec) (a : Vec) : Prop := ∀ r ∈ xs, Meets r a

def update (r a : Vec) : Vec :=
  if r.1*a.1 ≤ r.2*a.2 then a else (-r.2,-r.1)

def choose : List Vec → Vec
  | [] => (1,1)
  | r::xs => update r (choose xs)

def accept (xs : List Vec) : Bool :=
  let a := choose xs
  decide (0<a.2 ∧ a.2≤a.1) && xs.all (fun r => decide (r.1*a.1≤r.2*a.2))

variable {r a b c : Vec} {xs : List Vec}

private theorem cross (hb : Valid b) (hc : Valid c)
    (hx : r.1*(b.1*c.2) ≤ r.1*(c.1*b.2)) (ht : Meets r c) : Meets r b := by
  apply Int.le_of_mul_le_mul_left _ hc.1
  rw [Int.mul_left_comm c.2 r.1,Int.mul_comm c.2 b.1,Int.mul_left_comm c.2 r.2]
  have hp := Int.mul_le_mul_of_nonneg_right ht (Int.le_of_lt hb.1)
  rw [Int.mul_assoc,Int.mul_assoc] at hp
  exact Int.le_trans hx hp

theorem between (ha : Valid a) (hb : Valid b) (hc : Valid c)
    (hab : Le a b) (hbc : Le b c) (hu : Meets r a) (hv : Meets r c) : Meets r b := by
  by_cases hx : 0≤r.1
  · exact cross hb hc (Int.mul_le_mul_of_nonneg_left hbc hx) hv
  · exact cross hb ha (Int.mul_le_mul_of_nonpos_left (by omega) hab) hu

theorem extend (ha : Valid a) (hc : Valid c) (hac : Le a c) (h : Meets r c)
    (hf : ¬Meets r a) :
    Valid (-r.2,-r.1) ∧ Le a (-r.2,-r.1) ∧ Le (-r.2,-r.1) c ∧
      Meets r (-r.2,-r.1) := by
  have hn : r.1<0 := by
    by_cases hx : 0≤r.1
    · exact (hf (cross ha hc (Int.mul_le_mul_of_nonneg_left hac hx) h)).elim
    · omega
  unfold Meets at hf h
  have hl := Int.mul_le_mul_of_nonpos_left (Int.le_of_lt hn) ha.2
  have hy : r.2<r.1 := by
    by_cases h' : r.1≤r.2
    · have := Int.mul_le_mul_of_nonneg_right h' (Int.le_of_lt ha.1)
      omega
    · omega
  simp only [Valid,Le,Meets,Int.mul_neg,Int.neg_mul]
  rw [Int.mul_comm a.1 r.1,Int.mul_comm r.2 r.1,Int.mul_comm c.1 r.1]
  omega

theorem feasible (hc : Valid c) (h : Covers xs c) :
    Valid (choose xs) ∧ Le (choose xs) c ∧ Covers xs (choose xs) := by
  induction xs with
  | nil =>
    refine ⟨by unfold Valid choose;decide,?_,fun _ he => (List.not_mem_nil he).elim⟩
    simpa only [choose,Le,Int.one_mul,Int.mul_one] using hc.2
  | cons r xs ih =>
    have hr := h r (by simp)
    obtain ⟨ha,hac,ht⟩ := ih (fun t he => h t (List.mem_cons_of_mem r he))
    rw [choose,update]
    split
    next he =>
      refine ⟨ha,hac,?_⟩
      intro t hu
      rcases List.mem_cons.mp hu with rfl | h'
      · exact he
      · exact ht t h'
    next he =>
      obtain ⟨hb,hab,hbc,hm⟩ := extend ha hc hac hr he
      refine ⟨hb,hbc,?_⟩
      intro t hu
      rcases List.mem_cons.mp hu with rfl | h'
      · exact hm
      · exact between ha hb hc hab hbc (ht _ h') (h _ (List.mem_cons_of_mem _ h'))

theorem accept_iff :
    accept xs=true ↔ ∃ a, Valid a ∧ Covers xs a := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · intro h;exact ⟨choose xs,h⟩
  · rintro ⟨a,ha,h⟩
    have hh := feasible ha h
    exact ⟨hh.1,hh.2.2⟩

#print axioms accept_iff
end LangtonsAnt.Oblique.Chord.Fitter

namespace LangtonsAnt.Oblique.Chord
namespace Fitter

def row (α β : Nat) (u v : Point) : Vec :=
  (β*(v.1-u.1),α-β*(v.2-u.2))

def six (α β : Nat) (u v w : Point) : List Vec :=
  [row α β u v,row α β u w,row α β v u,row α β v w,row α β w u,row α β w v]

def Side (α β : Nat) (u v w : Point) : Prop :=
  ∃ a b W : Nat, ∃ B : Int, 0<b ∧ b≤a ∧ β*W≤α*b ∧
    Inside a b W B u ∧ Inside a b W B v ∧ Inside a b W B w

variable {α β a b : Nat} {u v w : Point}

theorem row_iff (hβ : 0<β) :
    Meets (row α β u v) (a,b) ↔ linear a b v ≤ linear a b u + (α*b/β:Nat) := by
  have hd := diff_iff (z:=linear a b v-linear a b u) (d:=α*b) hβ
  have h : Meets (row α β u v) (a,b) ↔
      (β:Int)*(linear a b v-linear a b u)≤((α*b:Nat):Int) := by
    rw [diff_linear,Int.natCast_mul,Int.mul_add]
    simp only [Meets,row,Int.sub_mul]
    rw [Int.mul_right_comm (β:Int) (v.1-u.1) (a:Int),
      Int.mul_right_comm (β:Int) (v.2-u.2) (b:Int),Int.mul_assoc,Int.mul_assoc (β:Int) (b:Int)]
    omega
  rw [h,hd]
  omega

theorem six_iff (hβ : 0<β) :
    Covers (six α β u v w) (a,b) ↔
      ∃ B, Inside a b (α*b/β) B u ∧ Inside a b (α*b/β) B v ∧ Inside a b (α*b/β) B w := by
  simp only [Covers,six,List.forall_mem_cons,row_iff (a:=a) (b:=b) hβ]
  constructor
  · intro h
    exact ⟨min (linear a b u) (min (linear a b v) (linear a b w)),by unfold Inside;omega⟩
  · rintro ⟨B,h⟩
    unfold Inside at h
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,List.forall_mem_nil _⟩

theorem side_iff (hβ : 0<β) :
    accept (six α β u v w)=true ↔ Side α β u v w := by
  rw [accept_iff]
  constructor
  · rintro ⟨p,hp,hh⟩
    unfold Valid at hp
    let a := p.1.toNat
    let b := p.2.toNat
    have hp' : p = ((a:Int),(b:Int)) := Prod.ext (by unfold a;omega) (by unfold b;omega)
    rw [hp'] at hh
    obtain ⟨B,hB⟩ := (six_iff hβ).mp hh
    exact ⟨a,b,_,B,by unfold b;omega,by unfold a b;omega,Nat.mul_div_le _ _,hB⟩
  · rintro ⟨a,b,W,B,hb,ha,hw,hu,hv,ht⟩
    have h : W≤α*b/β := (Nat.le_div_iff_mul_le hβ).mpr (by rw [Nat.mul_comm];exact hw)
    refine ⟨(a,b),?_,(six_iff hβ).mpr ⟨B,?_⟩⟩
    · change 0<(b:Int) ∧ (b:Int)≤a
      omega
    · unfold Inside at *
      omega

def swap (u : Point) : Point := (u.2,u.1)

theorem swap_inside {W : Nat} {B : Int} :
    Inside a b W B (swap u) ↔ Inside b a W B u := by
  simp only [Inside,linear,swap]
  rw [Int.add_comm ((a:Int)*u.2)]

theorem sides :
    Fit α β u v w ↔ Side α β u v w ∨ Side α β (swap u) (swap v) (swap w) := by
  simp only [Side,swap_inside]
  constructor
  · rintro ⟨a,b,W,B,ha,hb,hw,h⟩
    rcases Nat.le_total a b with h'|h'
    · rw [Nat.min_eq_left h'] at hw
      exact .inr ⟨b,a,W,B,ha,h',hw,h⟩
    · rw [Nat.min_eq_right h'] at hw
      exact .inl ⟨a,b,W,B,hb,h',hw,h⟩
  · rintro (⟨a,b,W,B,hb,hba,hw,h⟩|⟨b,a,W,B,ha,hab,hw,h⟩)
    · exact ⟨a,b,W,B,by omega,hb,by rw [Nat.min_eq_right hba];exact hw,h⟩
    · exact ⟨a,b,W,B,ha,by omega,by rw [Nat.min_eq_left hab];exact hw,h⟩

end Fitter
open Fitter

def test (α β : Nat) (u v w : Point) : Bool :=
  accept (six α β u v w) || accept (six α β (swap u) (swap v) (swap w))

variable {α β T : Nat} {u v w : Point} {s : State}

theorem test_iff (hβ : 0<β) : test α β u v w=true ↔ Fit α β u v w := by
  rw [test,Bool.or_eq_true,side_iff hβ,side_iff hβ,sides]

/-- A negative answer has a finite three-time witness; the test
uses only the six coordinates, not a board snapshot or a pose. -/
theorem obstruction (hβ : 0<β) (hf : FiniteSupport s.board) :
    ¬Exact s T α β ↔
      ∃ i j k, T≤i ∧ T≤j ∧ T≤k ∧
        test α β (run s i).pos (run s j).pos (run s k).pos=false := by
  rw [←samples_iff hβ hf]
  constructor
  · intro h
    apply Classical.byContradiction
    intro he
    apply h
    intro i j k hi hj hk
    apply (test_iff hβ).mp
    cases hh : test α β (run s i).pos (run s j).pos (run s k).pos
    · exact (he ⟨i,j,k,hi,hj,hk,hh⟩).elim
    · rfl
  · rintro ⟨i,j,k,hi,hj,hk,hh⟩ h
    have := (test_iff hβ).mpr (h _ _ _ hi hj hk)
    rw [hh] at this
    contradiction

#print axioms test_iff
#print axioms obstruction
end LangtonsAnt.Oblique.Chord

/-!
# Three samples even when the slope sign is unknown

An arbitrary sign can be chosen separately for every triple.
A long opposite-sign displacement forces the correct choice.
The normalized width and the requested initial time are preserved.
-/
namespace LangtonsAnt.Oblique.Chord

def Either (α β : Nat) (u v w : Point) : Prop :=
  Fit α β u v w ∨ Fit α β (rotatePoint .east u) (rotatePoint .east v) (rotatePoint .east w)

def Free (s : State) (T α β : Nat) : Prop :=
  ∀ i j k, T≤i → T≤j → T≤k → Either α β (run s i).pos (run s j).pos (run s k).pos

def Strip (s : State) (T α β : Nat) : Prop :=
  Exact s T α β ∨ Exact (rotateState .east s) T α β

variable {u v w : Point} {m n : Int} {α β T P t a b W : Nat} {B : Int} {s : State}

theorem Inside.flip (h : Inside a b W B u) :
    Inside a b W (-B-W) (rotatePoint .east (rotatePoint .east u)) := by
  simp only [Inside,linear,rotatePoint,Int.mul_neg] at h ⊢
  omega

theorem Fit.flip (h : Fit α β u v w) :
    Fit α β (rotatePoint .east (rotatePoint .east u)) (rotatePoint .east (rotatePoint .east v))
      (rotatePoint .east (rotatePoint .east w)) := by
  obtain ⟨a,b,W,B,ha,hb,hw,hu,hv,ht⟩ := h
  exact ⟨a,b,W,-B-W,ha,hb,hw,hu.flip,hv.flip,ht.flip⟩

theorem Free.rotate (h : Free s T α β) : Free (rotateState .east s) T α β := by
  intro i j k hi hj hk
  rw [rotate_run,rotate_run,rotate_run]
  rcases h i j k hi hj hk with h|h
  · exact .inr h.flip
  · exact .inl h

theorem Inside.comparable (hβ : 0<β) (ha : 0<a) (hb : 0<b) (hw : β*W≤α*min a b)
    (hu : Inside a b W B u) (hv : Inside a b W B v) (hn : NE u v) :
    v.1+v.2≤u.1+u.2+(α/β:Nat) := by
  have hr := cost_le_linear (k:=min a b) (r:=0) (by omega : min a b*(0+1)≤a)
    (by omega : min a b≤b) hn
  have hx : ((min a b:Nat):Int)*(cost 0 v - cost 0 u)≤W := by unfold Inside at hu hv;omega
  have hi := Int.mul_le_mul_of_nonneg_left hx (Int.natCast_nonneg β)
  have hh := Int.ofNat_le.mpr hw
  rw [Int.natCast_mul,Int.natCast_mul,Int.mul_comm (α:Int)] at hh
  rw [Int.mul_left_comm] at hi
  have ht : (β:Int)*(cost 0 v-cost 0 u)≤α :=
    Int.le_of_mul_le_mul_left (Int.le_trans hi hh) (by omega)
  have h := (diff_iff hβ).mp ht
  simp only [cost,Int.natCast_zero,Int.zero_add,Int.one_mul] at h
  omega

theorem Fit.both (h : Fit α β u v w) (hβ : 0<β) :
    (u.1≤w.1 → u.2≤w.2 → w.1+w.2≤u.1+u.2+(α/β:Nat)) ∧
    (w.1≤u.1 → w.2≤u.2 → u.1+u.2≤w.1+w.2+(α/β:Nat)) := by
  obtain ⟨a,b,W,B,ha,hb,hw,hu,_,ht⟩ := h
  exact ⟨fun hx hy => Inside.comparable hβ ha hb hw hu ht ⟨hx,hy⟩,
    fun hx hy => Inside.comparable hβ ha hb hw ht hu ⟨hx,hy⟩⟩

theorem Either.chord (h : Either α β u v w) (hβ : 0<β) :
    (u.1=w.1 → w.2≤u.2+(α/β:Nat)) ∧ (u.2=w.2 → w.1≤u.1+(α/β:Nat)) := by
  rcases h with h|h
  · have := h.both hβ;omega
  · have hh := h.both hβ
    simp only [rotatePoint] at hh
    omega

theorem Free.chords (h : Free s T α β) (hβ : 0<β) : Chords (run s T) (α/β) := by
  have hh (i j : Nat) := (h (T+i) (T+i) (T+j) (by omega) (by omega) (by omega)).chord hβ
  simp only [run_add] at hh
  exact ⟨fun i j => (hh i j).1,fun i j => (hh i j).2⟩

private theorem misaligned {D k : Nat} {p z : Point} (ho : Opposite m n)
    (h₂ : D+(z.1-p.1).natAbs<k ∧ D+(z.2-p.2).natAbs<k)
    (hw : (p.2≤z.2+k*n → -p.1≤-(z.1+k*m) → z.2+k*n+ -(z.1+k*m)≤p.2+ -p.1+D) ∧
      (z.2+k*n≤p.2 → -(z.1+k*m)≤-p.1 → p.2+ -p.1≤z.2+k*n+ -(z.1+k*m)+D)) :
    False := by
  rcases ho with ⟨hm,hn⟩|⟨hm,hn⟩
  · have hy := Int.mul_le_mul_of_nonneg_left (show n≤-1 by omega) (Int.natCast_nonneg k)
    have hx := Int.mul_le_mul_of_nonneg_left (show 1≤m by omega) (Int.natCast_nonneg k)
    rw [Int.mul_neg,Int.mul_one] at hy
    rw [Int.mul_one] at hx
    omega
  · have hy := Int.mul_le_mul_of_nonneg_left (show 1≤n by omega) (Int.natCast_nonneg k)
    have hx := Int.mul_le_mul_of_nonneg_left (show m≤-1 by omega) (Int.natCast_nonneg k)
    rw [Int.mul_neg,Int.mul_one] at hx
    rw [Int.mul_one] at hy
    omega

theorem Free.allowed (h : Free s T α β) (hβ : 0<β) (ho : Opposite m n)
    (hh : HighwayFrom s t P (m,n)) : Exact s T α β := by
  have ht : HighwayFrom s (T+t) P (m,n) := fun j hj => hh j (by omega)
  let D := α/β
  have h₀ : ∃ B : Int, Tube s T n.natAbs m.natAbs B (α*min n.natAbs m.natAbs/β) := by
    apply interval (f:=fun i => linear n.natAbs m.natAbs (run s i).pos)
    intro i j hi hj
    let z := (run s (T+t)).pos
    let p := (run s i).pos
    let q := (run s j).pos
    let k := reach α β p q z + (D + (z.1-p.1).natAbs + (z.2-p.2).natAbs + 1)
    have hk : reach α β p q z≤k := Nat.le_add_right _ _
    apply fixed_pair_after hβ ho ht hk
    have h₁ := h i j (T+t+P*k) hi hj (by omega)
    rcases h₁ with success|bad
    · exact success
    have hw := bad.both hβ
    rw [blocks_pos ht] at hw
    simp only [rotatePoint] at hw
    have h₂ : D+(z.1-p.1).natAbs<k ∧ D+(z.2-p.2).natAbs<k := by unfold k;omega
    exact (misaligned ho h₂ hw).elim
  obtain ⟨B,hB⟩ := h₀
  exact ⟨n.natAbs,m.natAbs,_,B,by unfold Opposite at ho;omega,by unfold Opposite at ho;omega,
    Nat.mul_div_le _ _,hB⟩

theorem free_iff (hβ : 0<β) (hf : FiniteSupport s.board) :
    Free s T α β ↔ Strip s T α β := by
  constructor
  · intro h
    rcases (h.chords hβ).orientation with hp|hq
    · obtain ⟨_,_,_,_,_,ho,_,_,hh,_⟩ := effective_tail hp hf
      exact .inl (h.allowed hβ ho hh)
    · rw [←rotate_run] at hq
      obtain ⟨_,_,_,_,_,ho,_,_,hh,_⟩ := effective_tail hq (finiteSupport_rotate hf .east)
      exact .inr (h.rotate.allowed hβ ho hh)
  · intro he i j k hi hj hk
    rcases he with h|h
    · exact .inl (h.prefixes.samples i j k hi hj hk)
    · have h₁ := h.prefixes.samples i j k hi hj hk
      rw [rotate_run,rotate_run,rotate_run] at h₁
      exact .inr h₁

def anyTest (α β : Nat) (u v w : Point) : Bool :=
  test α β u v w || test α β (rotatePoint .east u) (rotatePoint .east v) (rotatePoint .east w)

theorem any_iff (hβ : 0<β) : anyTest α β u v w=true ↔ Either α β u v w := by
  rw [anyTest,Bool.or_eq_true,test_iff hβ,test_iff hβ,Either]

theorem any_obstruction (hβ : 0<β) (hf : FiniteSupport s.board) :
    ¬Strip s T α β ↔ ∃ i j k, T≤i ∧ T≤j ∧ T≤k ∧
      anyTest α β (run s i).pos (run s j).pos (run s k).pos=false := by
  rw [←free_iff hβ hf]
  constructor
  · intro h
    apply Classical.byContradiction
    intro he
    apply h
    intro i j k hi hj hk
    apply (any_iff hβ).mp
    cases hh : anyTest α β (run s i).pos (run s j).pos (run s k).pos
    · exact (he ⟨i,j,k,hi,hj,hk,hh⟩).elim
    · rfl
  · rintro ⟨i,j,k,hi,hj,hk,hh⟩ h
    have := (any_iff hβ).mpr (h _ _ _ hi hj hk)
    rw [hh] at this
    contradiction

#print axioms Free.allowed
#print axioms Free.chords
#print axioms free_iff
#print axioms any_iff
#print axioms any_obstruction
end LangtonsAnt.Oblique.Chord

/-!
# Exact finite translation test

Project the first block onto forward arithmetic rays in the proposed
translation direction. The board after the block has to agree with the
translated initial board on precisely those rays. The checker examines
only support mismatches, and each membership test uses division and a
single reconstruction, not a search to a coordinate-dependent cutoff.
-/
namespace LangtonsAnt.Oblique.Footprint

def ray (v p : Point) (k : Nat) : Point :=
  (p.1 + (k:Int)*v.1, p.2 + (k:Int)*v.2)

def Future (r : State) (P : Nat) (v p : Point) : Prop :=
  ∃ i k : Nat, i<P ∧ p=ray v (run r i).pos k

def Match (r z : State) : Prop := r.pos=z.pos ∧ r.dir=z.dir

variable {s r z : State} {P k i n t : Nat} {v p : Point}

theorem zero (v p : Point) : ray v p 0=p := by simp [ray]

theorem more (v p : Point) (k : Nat) :
    ray v p (k+1)=addPoint v (ray v p k) := by
  apply Prod.ext <;> simp only [ray,addPoint,Int.natCast_succ,Int.add_mul,Int.one_mul] <;> omega

theorem agree (hs : ∀ i, i<n → Match (run r i) (run z i)) (p : Point) :
    (run r n).board p = (run z n).board p ↔ r.board p=z.board p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ih (fun i hi => hs i (by omega))
    have he := (hs n (by omega)).1
    simp only [run_succ,step,flip,he]
    split <;> simp [h]

theorem read (hl : Match r z) (hh : Match (step r) (step z)) :
    r.board r.pos=z.board r.pos := by
  have h : turn (r.board r.pos) r.dir=turn (z.board z.pos) z.dir := hh.2
  rw [←hl.1,←hl.2] at h
  have hi (c d : Bool) (dir : Direction) (he : turn c dir=turn d dir) : c=d := by
    cases c <;> cases d <;> cases dir <;> first | rfl | contradiction
  exact hi _ _ _ h

theorem advance (hl : Match r z) (hc : r.board r.pos=z.board r.pos) :
    Match (step r) (step z) := by
  simp [Match,step,←hl.1,←hl.2,hc]

theorem reached (hp : 0<P)
    (h : ∀ i, i<n → (run r (i+P)).pos=addPoint v (run r i).pos) :
    Future r P v (run r n).pos := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n<P
    · exact ⟨n,0,hn,(zero v _).symm⟩
    have hj : n-P<n := by omega
    obtain ⟨i,k,hi,hk⟩ := ih (n-P) hj (fun d hd => h d (by omega))
    have he := h (n-P) hj
    rw [Nat.sub_add_cancel (by omega : P≤n),hk] at he
    exact ⟨i,k+1,hi,by rw [more,he]⟩

theorem align (s : State) (P : Nat) (v : Point) :
    HighwayFrom s 0 P v ↔ ∀ n, Match (run (translate v s) n) (run (run s P) n) := by
  constructor
  · intro h n
    obtain ⟨hp,hd⟩ := h n (Nat.zero_le _)
    rw [translate_run,←run_add,Nat.add_comm P n]
    change addPoint v (run s n).pos=(run s (n+P)).pos ∧ (run s n).dir=(run s (n+P)).dir
    rw [hp,hd]
    simp [addPoint,Int.add_comm]
  · intro h n _
    have he := h n
    rw [translate_run,←run_add,Nat.add_comm P n] at he
    rw [←he.1,←he.2]
    simp [translate,addPoint,Int.add_comm]

theorem next_pos (h : Match (run (translate v s) i) (run (run s P) i)) :
    (run (translate v s) (i+P)).pos=addPoint v (run (translate v s) i).pos := by
  have hc := h.1
  rw [←run_add,Nat.add_comm P i] at hc
  rw [translate_run]
  exact congrArg (addPoint v) hc.symm

theorem block (h : ∀ j, Match (run (translate v s) j) (run (run s P) j)) (i k : Nat) :
    (run (translate v s) (i+P*k)).pos=ray v (run (translate v s) i).pos k := by
  induction k with
  | zero => rw [zero,Nat.mul_zero,Nat.add_zero]
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,next_pos (h _),ih,more]

theorem physical (hp : 0<P) :
    HighwayFrom s 0 P v ↔
      Match (translate v s) (run s P) ∧
        ∀ p, Future (translate v s) P v p → (translate v s).board p=(run s P).board p := by
  rw [align]
  constructor
  · intro h
    refine ⟨h 0,?_⟩
    rintro p ⟨i,k,_,rfl⟩
    rw [←block h]
    apply (agree (n:=i+P*k) (fun j _ => h j) _).mp
    exact read (h _) (h (i+P*k+1))
  · rintro ⟨h₀,h⟩ n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      cases n with
      | zero => exact h₀
      | succ n =>
        apply advance (ih n (by omega))
        apply (agree (n:=n) (fun j hj => ih j (by omega)) _).mpr
        exact h _ (reached hp (fun j hj => next_pos (ih j (by omega))))

def count (v p q : Point) : Nat :=
  if v.1≠0 then ((q.1-p.1)/v.1).toNat else ((q.2-p.2)/v.2).toNat

def onRay (v p q : Point) : Bool := decide (q=ray v p (count v p q))

theorem onRay_iff {q : Point} : onRay v p q=true ↔ ∃ k, q=ray v p k := by
  rw [onRay,decide_eq_true_eq]
  constructor
  · intro h; exact ⟨_,h⟩
  · rintro ⟨n,rfl⟩
    have cancel (x y : Int) : x+y-x=y := by omega
    by_cases hx : v.1≠0
    · simp only [count,ray,ite_eq_left hx,cancel,Int.mul_ediv_cancel _ hx,
        Int.toNat_natCast]
    by_cases hy : v.2≠0
    · simp only [count,ray,ite_eq_right hx,cancel,Int.mul_ediv_cancel _ hy,
        Int.toNat_natCast]
    · simp [ray,show v.1=0 by omega,show v.2=0 by omega]

def touches (f : FiniteState) (P : Nat) (v p : Point) : Bool :=
  (List.range P).any (fun i => onRay v (f.run i).pos p)

theorem touches_iff {f : FiniteState} : touches f P v p=true ↔ Future f.toState P v p := by
  simp only [touches,List.any_eq_true,List.mem_range,onRay_iff,Future,← FiniteState.toState_run]
  constructor
  · rintro ⟨i,hi,k,hk⟩;exact ⟨i,k,hi,hk⟩
  · rintro ⟨i,k,hi,hk⟩;exact ⟨i,hi,k,hk⟩

def same (r z : FiniteState) (P : Nat) (v : Point) : Bool :=
  decide (r.pos=z.pos ∧ r.dir=z.dir) &&
    (r.black++z.black).all (fun p => r.toState.board p == z.toState.board p || !touches r P v p)

theorem same_iff {f g : FiniteState} : same f g P v=true ↔ Match f.toState g.toState ∧
    ∀ p, Future f.toState P v p → f.toState.board p=g.toState.board p := by
  simp only [same,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',decide_eq_true_eq,List.mem_append]
  constructor
  · rintro ⟨h₀,h⟩
    refine ⟨h₀,fun p hp => ?_⟩
    by_cases hs : p∈f.black ∨ p∈g.black
    · exact (h p hs).resolve_right (by rw [touches_iff.mpr hp];decide)
    · have hf : p∉f.black := fun hz => hs (.inl hz)
      have hg : p∉g.black := fun hz => hs (.inr hz)
      simp [FiniteState.toState,hf,hg]
  · rintro ⟨h₀,h⟩
    refine ⟨h₀,fun p _ => ?_⟩
    by_cases t : touches f P v p=true
    · exact .inl (h p (touches_iff.mp t))
    · exact .inr (Bool.eq_false_iff.mpr t)

def check (f : FiniteState) (t P : Nat) (v : Point) : Bool :=
  let g := f.run t
  same (g.translate v) (g.run P) P v

theorem check_iff {f : FiniteState} (hp : 0<P) :
    check f t P v=true ↔ HighwayFrom f.toState t P v := by
  simp only [check,same_iff,FiniteState.toState_translate,FiniteState.toState_run]
  rw [←physical hp]
  constructor
  · intro h i hi
    obtain ⟨n,rfl⟩ := Nat.le.dest hi
    simpa only [←run_add,Nat.add_assoc] using h n (Nat.zero_le _)
  · intro h i _
    simpa only [←run_add,Nat.add_assoc] using h (t+i) (by omega)

#print axioms physical
#print axioms check_iff
end LangtonsAnt.Oblique.Footprint
