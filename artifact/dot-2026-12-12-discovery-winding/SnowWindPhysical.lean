import SnowWindPotential
import Symmetry

/-!
# One charge per height

Injectivity of the chord path allows erasing one potential
deficit point on each payment. On either parity of heights the
whole reserve is at most R²; for a=1 one saves another R units.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding

private theorem erase_value (f : Point → Int) (p : Point) (ps : List Point) (h : p∈ps) :
    ((ps.erase p).map f).sum+f p=(ps.map f).sum := by
  induction ps with
  | nil => contradiction
  | cons q qs ih =>
    by_cases he : q=p
    · rw [he,List.erase_cons_head,List.map_cons,List.sum_cons,Int.add_comm]
    rw [List.erase_cons_tail (by simpa using he : ¬(q==p)),
      List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    have hg : p∈qs := (List.mem_cons.mp h).resolve_left (Ne.symm he)
    rw [Int.add_assoc,ih hg]

theorem pay_once (f : Point → Int) (hf : ∀ p, 0≤f p) (n : Nat) (z : Nat → Point)
    (simple : ∀ i j, i<j → j<n → z i≠z j)
    (ps : List Point) (cover : ∀ i, i<n → 0<f (z i) → z i∈ps) :
    total n (fun i => f (z i)) ≤ (ps.map f).sum := by
  induction n generalizing ps with
  | zero =>
    rw [total]
    clear simple cover
    induction ps with
    | nil => exact Int.le_refl _
    | cons p ps ih => rw [List.map_cons,List.sum_cons];exact Int.add_nonneg (hf p) ih
  | succ n ih =>
    have hi := ih (fun i j a b => simple i j a (by omega))
    rw [total]
    by_cases hp : 0<f (z n)
    · have he := erase_value f (z n) ps (cover n (by omega) hp)
      have hb := hi (ps.erase (z n)) (fun i h hi =>
        (List.mem_erase_of_ne (simple i n h (by omega))).mpr (cover i (by omega) hi))
      omega
    · have hb := hi ps (fun i h => cover i (by omega))
      omega

def pool (a : Int) (n : Nat) := (List.range n).map fun j : Nat => ((-1,2*(j:Int)+1+a) : Point)

theorem in_pool {a : Int} {p : Point} {R : Nat} (h : 0<miss R a p) :
    p∈pool a R := by
  unfold miss at h
  split at h
  next hg =>
    refine List.mem_map.mpr ⟨((p.2-1)/2).toNat,List.mem_range.mpr (by omega),?_⟩
    apply Prod.ext <;> simp only <;> omega
  next => omega

theorem pool_value {a : Int} (ha : 0≤a ∧ a≤1) {R n : Nat} (hn : n≤R) :
    ((pool a n).map (miss R a)).sum ≤ 2*(R:Int)*(n:Int)-(n:Int)*(n:Int)-a*(n:Int) := by
  induction n with
  | zero => simp [pool]
  | succ n ih =>
    have hb := ih (by omega)
    have hh : miss R a (-1,2*(n:Int)+1+a) ≤ 2*(R:Int)-2*(n:Int)-1-a := by
      unfold miss
      split <;> omega
    have eq : pool a (n+1)=pool a n ++ [(-1,2*(n:Int)+1+a)] := by
      simp [pool,List.range_succ]
    rw [eq,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Int.natCast_succ,
      Int.mul_add (2*(R:Int)),Int.mul_add ((n:Int)+1),Int.add_mul,Int.mul_add a]
    simp only [Int.mul_one,Int.one_mul]
    omega

theorem reserve (R n : Nat) (a : Int) (ha : 0≤a ∧ a≤1) (z : Nat → Point)
    (simple : ∀ i j, i<j → j<n → z i≠z j) :
    total n (fun i => miss R a (z i))≤(R:Int)*(R:Int)-a*(R:Int) := by
  have hb := pay_once _ (miss_nonneg R a) n z simple (pool a R) (fun _ _ => in_pool)
  have hv := pool_value ha (Nat.le_refl R)
  rw [Int.mul_assoc] at hv
  omega

#print axioms pay_once
#print axioms pool_value
#print axioms reserve
end LangtonsAnt.Oblique.Clock.Snow.Winding

/-!
# Applying the height potential at both endpoints

The end chord of the first integral is the start chord of the
second, so its height cancels. Both remaining boundary chords
are unit vectors. Keep the checkerboard phase term at both ends.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Path

variable (s : Path) {n : Nat}

theorem alternate (i : Nat) : axis (s.d (i+1))+axis (s.d i)=1 := by
  rw [s.bend,axis_turn]

theorem simple_left (h : s.Simple (n+2)) :
    ∀ i j, i<j → j<n → s.chord 0 (i+1)≠s.chord 0 (j+1) := by
  intro i j hi hj he
  apply h (i+1) (j+1) (by omega) (by omega)
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp only [chord,gap] at hx hy
  apply Prod.ext <;> omega

theorem simple_right (h : s.Simple (n+2)) :
    ∀ i j, i<j → j<n → s.chord i (n+1)≠s.chord j (n+1) := by
  intro i j hi hj he
  apply h i j hi (by omega)
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp only [chord,gap] at hx hy
  apply Prod.ext <;> omega

theorem from_phase : phase (s.chord 0 1) (s.d 1)=axis (s.d 0) := by
  rw [s.adj 0,s.bend 0]
  cases s.d 0 <;> cases s.b 1 <;> rfl

theorem to_phase (n : Nat) :
    phase (s.chord 0 (n+1)) (neg (s.d 0))=1-axis (s.d n) := by
  have ht (i : Nat) :
      phase (s.chord i (n+1)) (neg (s.d i))=phase (s.chord 0 (n+1)) (neg (s.d 0)) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have he : axis (neg (s.d (i+1)))+axis (neg (s.d i))=1 := by
        rw [axis_neg,axis_neg,s.alternate]
      rw [s.left,phase_step _ _ _ he,ih]
  rw [←ht n,s.adj]
  cases s.d n <;> rfl

def fromJ (n : Nat) := total n (fun i => s.A 0 (i+1))
def toJ (n : Nat) := total n (fun i => s.B i (n+1))
def fromU (n : Nat) := total n (fun i => up (s.d (i+1)))
def toU (n : Nat) := total n (fun i => up (neg (s.d i)))

theorem from_bound (h : s.Simple (n+2)) (R : Nat) :
    2*(R:Int)*s.fromJ n+clip R (s.chord 0 (n+1)) ≤
      s.fromU n+(R:Int)*(R:Int)-axis (s.d 0)*(R:Int) := by
  have hg := integral R n (fun i => s.chord 0 (i+1)) (fun i => s.d (i+1))
      (fun i => s.right 0 (i+1)) (fun i => s.alternate (i+1))
  rw [s.from_phase,s.adj 0,clip_unit] at hg
  have hc := reserve R n _ (axis_range (s.d 0)) _ (s.simple_left h)
  unfold fromJ A fromU
  omega

theorem to_bound (h : s.Simple (n+2)) (R : Nat) :
    2*(R:Int)*s.toJ n ≤ clip R (s.chord 0 (n+1))+
      s.toU n+(R:Int)*(R:Int)-(1-axis (s.d n))*(R:Int) := by
  have he (i : Nat) : axis (neg (s.d (i+1)))+axis (neg (s.d i))=1 := by
    rw [axis_neg,axis_neg,s.alternate]
  have hg := integral R n (fun i => s.chord i (n+1)) (fun i => neg (s.d i))
      (fun i => s.left i (n+1)) he
  rw [s.to_phase,s.adj n,clip_unit] at hg
  have ha : 0≤1-axis (s.d n) ∧ 1-axis (s.d n)≤1 := by have := axis_range (s.d n);omega
  have hc := reserve R n _ ha _ (s.simple_right h)
  unfold toJ B toU
  omega

theorem rises (n : Nat) :
    2*(s.fromU n+s.toU n+up (s.d 0)+up (neg (s.d n))) =
      (n:Int)+axis (s.d 0)+axis (s.d n) := by
  unfold fromU toU
  induction n with
  | zero => simp only [total,Int.ofNat_zero];have := up_pair (s.d 0);omega
  | succ n ih =>
    have := s.alternate n
    have := up_pair (s.d (n+1))
    simp only [total,Int.natCast_succ]
    omega

#print axioms from_bound
#print axioms to_bound
#print axioms rises
end LangtonsAnt.Oblique.Clock.Snow.Winding.Path

/-!
# A one-parameter winding bound

Orienting the first outgoing edge south leaves no endpoint loss:
an adverse axis or edge-label remainder is paid by the checkerboard
discount or the missing final rise. The integer radius is arbitrary.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Path

variable (s : Path) {N n : Nat}

def turns (N : Nat) := total N (fun i => weight (s.b i))

theorem span (h : s.Simple (n+2)) :
    s.turns (n+2) ≤ 2+label (s.d n)-label (s.d 0)+4*(s.fromJ n+s.toJ n) := by
  have hm := s.lift h
  have ht := total_head n (fun i => weight (s.b i))
  have := weight_upper (s.b 0)
  have := weight_upper (s.b (n+1))
  unfold turns fromJ toJ
  change total (n+1) (fun i => weight (s.b i))+weight (s.b (n+1)) ≤ _
  omega

set_option maxHeartbeats 800000 in
theorem south (h : s.Simple (n+2)) (e : s.d 0=.south) (R : Nat) :
    (R:Int)*s.turns (n+2)≤(n:Int)+4*((R:Int)*(R:Int)) := by
  by_cases hr : R=0
  · simp [hr]
  have hℓ := s.from_bound h R
  have hr' := s.to_bound h R
  have hh := s.rises n
  have hs := s.span h
  rw [e,show label .south=2 from rfl] at hs
  rw [e,show axis .south=1 from rfl,Int.one_mul,Int.mul_assoc 2] at hℓ
  rw [e,show axis .south=1 from rfl,show up .south=0 from rfl] at hh
  rw [Int.mul_assoc 2] at hr'
  have he : s.turns (n+2) ≤ label (s.d n)+4*(s.fromJ n+s.toJ n) := by omega
  have hm := Int.mul_le_mul_of_nonneg_left he (Int.natCast_nonneg R)
  rw [Int.mul_add,Int.mul_left_comm (R:Int) 4,Int.mul_add (R:Int)] at hm
  cases hd : s.d n <;>
    simp [hd,axis,up,neg,label] at hh hr' hm <;> omega

def rotated (r : Direction) : Path where
  p := fun i => rotatePoint r (s.p i)
  d := fun i => rotateDir r (s.d i)
  b := s.b
  walk := fun i => by rw [s.walk,rotatePoint_move]
  bend := fun i => by rw [s.bend,rotateDir_turn]

theorem rotate_simple (h : s.Simple N) (r : Direction) : (s.rotated r).Simple N := by
  intro i j hi hj he
  apply h i j hi hj
  have ht := congrArg (rotatePoint (inverseRotation r)) he
  simpa only [rotated,rotatePoint_inverse] using ht

theorem linear (h : s.Simple (n+2)) (R : Nat) :
    (R:Int)*s.turns (n+2)≤(n:Int)+4*((R:Int)*(R:Int)) := by
  let r := neg (inverseRotation (s.d 0))
  have he : (s.rotated r).d 0=.south := by
    change rotateDir (neg (inverseRotation (s.d 0))) (s.d 0)=.south
    cases s.d 0 <;> rfl
  exact (s.rotated r).south (s.rotate_simple h r) he R

#print axioms span
#print axioms south
#print axioms linear
end LangtonsAnt.Oblique.Clock.Snow.Winding.Path

/-!
# A quadratic loss against unequal turn counts

Reflection exchanges black and white turns in this geometric
lemma. Rounding the parameter to the nearest integer costs
at most sixteen in the square. The winding bound is not claimed
to have the optimal leading constant.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding

theorem complete {x : Int} {n : Nat} (hx : 0≤x)
    (h : ∀ R : Nat, (R:Int)*x≤(n:Int)+4*((R:Int)*(R:Int))) :
    x*x ≤ 16*(n:Int)+16 := by
  let R := ((x+4)/8).toNat
  have low : -4≤8*(R:Int)-x := by unfold R;omega
  have high : 8*(R:Int)-x≤4 := by unfold R;omega
  have hs : (8*(R:Int)-x)*(8*(R:Int)-x)≤16 := by
    have hs := Int.mul_nonneg (show 0≤4-(8*(R:Int)-x) by omega)
        (show 0≤4+(8*(R:Int)-x) by omega)
    rw [Int.sub_mul,Int.mul_add,Int.mul_add] at hs
    omega
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_assoc 8,Int.mul_left_comm (R:Int) 8,
    Int.mul_assoc 8,Int.mul_left_comm x 8,Int.mul_comm x (R:Int)] at hs
  have := h R
  omega

def flipP (p : Point) : Point := (-p.1,p.2)

def flipD : Direction → Direction
  | .north => .north
  | .east => .west
  | .south => .south
  | .west => .east

theorem flip_turn (b : Bool) (d : Direction) :
    flipD (turn b d)=turn (!b) (flipD d) := by cases b <;> cases d <;> rfl

theorem flip_step (p : Point) (d : Direction) :
    flipP (move p d)=move (flipP p) (flipD d) := by
  cases d <;> simp [flipP,move,flipD] <;> omega

namespace Path

variable (s : Path) {N n : Nat}

def reflected : Path where
  p := fun i => flipP (s.p i)
  d := fun i => flipD (s.d i)
  b := fun i => !(s.b i)
  walk := fun i => by rw [s.walk,flip_step]
  bend := fun i => by rw [s.bend,flip_turn]

theorem reflect_simple (h : s.Simple N) : s.reflected.Simple N := by
  intro i j hi hj he
  apply h i j hi hj
  have ht := congrArg flipP he
  simpa only [reflected,flipP,Int.neg_neg] using ht

theorem opposite (N : Nat) : s.reflected.turns N= -s.turns N := by
  unfold turns
  induction N with
  | zero => simp [total]
  | succ N ih =>
    have he : weight (s.reflected.b N)= -weight (s.b N) := by
      change weight (!(s.b N))=_
      cases s.b N <;> rfl
    simp only [total,ih,he]
    omega

theorem squared (h : s.Simple (n+2)) :
    s.turns (n+2)*s.turns (n+2)≤16*(n:Int)+16 := by
  by_cases hx : 0≤s.turns (n+2)
  · exact complete hx (s.linear h)
  have hh : 0≤s.reflected.turns (n+2) := by rw [s.opposite];omega
  have hs := complete hh (s.reflected.linear (s.reflect_simple h))
  rwa [s.opposite,Int.neg_mul_neg] at hs

theorem all (h : s.Simple N) :
    s.turns N*s.turns N≤16*(((N-1:Nat):Int))+1 := by
  cases N with
  | zero => simp [turns,total]
  | succ n =>
    cases n with
    | zero =>
      simp only [turns,total,Int.zero_add]
      cases s.b 0 <;> decide
    | succ n =>
      change s.turns (n+2)*s.turns (n+2) ≤ _
      have := s.squared h
      omega

#print axioms opposite
#print axioms squared
end Path
end LangtonsAnt.Oblique.Clock.Snow.Winding

/-!
# Consequences for all-fresh ant runs

The premise concerns only the queried positions in [0,N).
The final position at time N may coincide with any earlier one.
No support assumption is needed for the two-sided bound on
white versus black discoveries. A finite list of initially black
sites then gives a one-sided bound on possible lengths.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding
open Survey

variable {s : State} {i n N : Nat}

def orbit (s : State) : Path where
  p := fun i => (run s i).pos
  d := fun i => (run s (i+1)).dir
  b := readColor s
  walk := fun _ => rfl
  bend := fun _ => rfl

theorem size (s : State) (n : Nat) : reach s n≤n := by
  have h := (Survey.gap s 0 n).2
  simpa only [Nat.zero_add,show reach s 0=0 from rfl] using h

theorem first (hv : reach s N=N) (hi : i<N) : Survey.fresh s i=true := by
  have hg := (Survey.gap s (i+1) (N-(i+1))).2
  rw [Nat.add_sub_of_le hi] at hg
  have := size s i
  cases he : Survey.fresh s i with
  | true => rfl
  | false =>
    have h : reach s (i+1)=reach s i := by
      unfold reach;rw [advance,he];rfl
    omega

theorem simple (hv : reach s N=N) : (orbit s).Simple N := by
  intro i j hi hj
  exact fresh_iff.mp (first hv hj) i hi

theorem score (hv : reach s N=N) :
    (orbit s).turns N=2*(white s N:Int)-(N:Int) := by
  unfold Path.turns
  induction N with
  | zero => rfl
  | succ N ih =>
    have hf := first hv (Nat.lt_succ_self _)
    have hN : reach s N=N := by
      have hg := (Survey.gap s N 1).2
      have := size s N
      omega
    have hc := ih hN
    rw [total,white_step]
    change _+weight (readColor s N)=_
    unfold tick
    rw [hf,hc]
    cases he : readColor s N <;> simp [weight] <;> omega

theorem quadratic (hv : reach s (n+2)=n+2) :
    let D := 2*(white s (n+2):Int)-((n+2:Nat):Int)
    D*D≤16*(n:Int)+16 := by
  have hs := (orbit s).squared (simple hv)
  rw [score hv] at hs
  exact hs

theorem arbitrary (hv : reach s N=N) :
    let D := 2*(white s N:Int)-(N:Int)
    D*D≤16*(((N-1:Nat):Int))+1 := by
  have hs := (orbit s).all (simple hv)
  rw [score hv] at hs
  exact hs

theorem finite_linear (f : FiniteState) (hv : reach f.toState N=N) (R : Nat) :
    R*N≤N+2*R*f.black.length+4*(R*R) := by
  have hc := charge (s:=f.toState) (ps:=f.black)
    (fun _ h => of_decide_eq_true h) N
  cases N with
  | zero => simp
  | succ n =>
    cases n with
    | zero =>
      by_cases hr : R=0
      · simp [hr]
      have := Nat.mul_le_mul_right R (show 1≤R by omega)
      omega
    | succ n =>
      have ht := (orbit f.toState).linear (simple hv) R
      rw [score hv] at ht
      have hx : ((n+1+1:Nat):Int)-2*(f.black.length:Int)≤
          2*(white f.toState (n+1+1):Int)-((n+1+1:Nat):Int) := by omega
      have he := Int.le_trans (Int.mul_le_mul_of_nonneg_left hx (Int.natCast_nonneg R)) ht
      rw [Int.mul_sub,Int.mul_left_comm (R:Int) 2] at he
      rw [Nat.mul_assoc 2 R]
      omega

theorem finite_square (f : FiniteState) (hv : reach f.toState N=N) :
    (N-2*f.black.length-8)*(N-2*f.black.length-8)≤32*f.black.length+48 := by
  by_cases hh : N≤2*f.black.length+8
  · rw [show N-2*f.black.length-8=0 by omega]
    omega
  obtain ⟨n,hn⟩ : ∃ n, N=n+2 := ⟨N-2,by omega⟩
  subst N
  have hc := charge (s:=f.toState) (ps:=f.black)
    (fun _ h => of_decide_eq_true h) (n+2)
  let x : Int := ↑(n+2-2*f.black.length-8)
  have hg : x+8≤2*(white f.toState (n+2):Int)-((n+2:Nat):Int) := by unfold x;omega
  have hx : 0≤x := Int.natCast_nonneg _
  have he := Int.mul_le_mul hg hg (by omega) (by omega)
  have hl := Int.le_trans he (quadratic hv)
  rw [Int.add_mul,Int.mul_add,Int.mul_add] at hl
  unfold x at hl
  omega

#print axioms score
#print axioms quadratic
#print axioms arbitrary
#print axioms finite_linear
#print axioms finite_square
end LangtonsAnt.Oblique.Clock.Snow.Winding
