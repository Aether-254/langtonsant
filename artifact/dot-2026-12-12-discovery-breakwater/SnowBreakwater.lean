import SnowJetty
import SnowTurnArm
import Init.Data.Nat.Sqrt.Lemmas

/-!
# Lower bounds with no density fixed in advance

Let V be the maximum over finite starts of a prescribed total
mark count B. On 2B ≤ N ≤ 8B put S = 3V−2N−2B, which is
nonnegative by Harbor.lower.

The reflected arm controls the near-all-fresh regime. When an
arm is long enough but the rail attachment is unaffordable by
at most three queries, use the bare spiral and monotonicity.
Otherwise choose the number of rail marks by rounding *up* and
discard at most five terminal queries, on the same initial board.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Breakwater
open Survey Surf Winding

variable {B N V k : Nat}

theorem basic (lo : 2*B≤N) (hi : N≤8*B) (hv : Wins B N V) :
    V≤N ∧ 2*N+2*B≤3*V := by
  obtain ⟨f,_,_,he⟩ := hv.1
  have h₁ := size f.toState N
  obtain ⟨g,hg,hb,hl⟩ := Harbor.lower B N (by omega)
  have := hv.2 g hg hb
  unfold Harbor.base at hl
  omega

theorem all_fresh (hk : k*k≤B) (hv : Wins B N V) :
    2*B+2*k+3≤V+(2*B+2*k+3-N) := by
  have hh : (2*k)*(2*k)≤4*B+1 := by
    rw [Nat.mul_assoc 2 k,Nat.mul_left_comm k 2 k]
    omega
  obtain ⟨f,hd,hb,_,_,hm,_⟩ := Spiral.exact_marks hh
  have hi := Jetty.approach hv (2*B+3+2*k) (2*B+3+2*k) ⟨f,hd,hb,hm⟩
  omega

theorem rounded (hn : 2*B+2*k+7≤N) (hk : N+6*(k*k)≤8*B) :
    ∃ f : FiniteState, ∃ n, f.black.Nodup ∧ f.black.length=B ∧
      N≤n ∧ n≤N+5 ∧ 3*reach f.toState n=2*n+2*B+2*k+3 ∧
      2*N+2*B+2*k≤3*reach f.toState N+2 := by
  let b := (N-(2*B+2*k+1))/6
  have hb : 0<b ∧ b+k*k≤B ∧ 6*b+2*B+2*k+1≤N ∧ N≤6*b+2*B+2*k+6 := by
    unfold b
    omega
  obtain ⟨f,hd,he,ht,_⟩ := TurnArm.splice (m:=B-b) hb.1 (k:=k) (by omega)
  let n := 8*b+2*(B-b)+2*k+6
  have hh := Harbor.truncate f.toState N n
  refine ⟨f,n,hd,by omega,?_,?_,?_,?_⟩
  all_goals unfold n at *;omega

theorem west (lo : 2*B≤N) (hn : V<N)
    (hk : N+6*(k*k)≤8*B) (hv : Wins B N V) :
    2*k≤excess N B V+3 := by
  by_cases h : 2*B+2*k+7≤N
  · obtain ⟨f,_,hd,hb,_,_,_,he⟩ := rounded h hk
    have := hv.2 f hd hb
    unfold excess
    omega
  have := all_fresh (show k*k≤B by omega) hv
  unfold excess
  omega

theorem west_sq (lo : 2*B≤N) (hn : V<N) (hv : Wins B N V) :
    let S := excess N B V
    16*B<2*N+3*(S*S)+30*S+75 := by
  let S := excess N B V
  let k := (S+5)/2
  have hh : 8*B<N+6*(k*k) := by
    apply Nat.lt_of_not_ge
    intro hk
    have := west lo hn hk hv
    unfold k S at *
    omega
  have hu := Nat.mul_le_mul (show 2*k≤S+5 by unfold k;omega)
    (show 2*k≤S+5 by unfold k;omega)
  rw [Nat.mul_assoc 2 k,Nat.mul_left_comm k 2 k,Nat.add_mul,
    Nat.mul_add S,Nat.mul_add 5,Nat.mul_comm S 5] at hu
  change 16*B<2*N+3*(S*S)+30*S+75
  omega

theorem east (hv : Wins B N V) :
    let S := excess N B V
    8*B≤N+11*S+2 ∨ N≤2*B+3*(S*S)+7*S+15 := by
  let S := excess N B V
  change 8*B≤N+11*S+2 ∨ N≤2*B+3*(S*S)+7*S+15
  by_cases h : 8*B≤N+11*S+2
  · exact .inl h
  right
  apply Nat.le_of_not_gt
  intro he
  have ht : (S+1)*(S+1)=S*S+2*S+1 := by
    rw [Nat.succ_mul S (S+1),Nat.mul_succ S S]
    omega
  obtain ⟨f,_,hd,hb,_,_,_,_,hl⟩ :=
    Harbor.lift (S+1) B N (by omega) (by omega)
  have := hv.2 f hd hb
  unfold S excess at *
  omega

theorem alternatives (lo : 2*B≤N) (hi : N≤8*B) (hv : Wins B N V) :
    let S := excess N B V
    V=N ∨ 8*B≤N+11*S+2 ∨ 6*N<27*(S*S)+86*S+195 := by
  have hl := (basic lo hi hv).1
  rcases (show V=N ∨ V<N by omega) with he|hn
  · exact .inl he
  have := west_sq lo hn hv
  have := east hv
  dsimp only at *
  omega

#print axioms basic
#print axioms all_fresh
#print axioms rounded
#print axioms west
#print axioms west_sq
#print axioms east
#print axioms alternatives
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Breakwater

/-!
# A matching three-regime estimate

The measured scale is the minimum of the distances (in the
appropriate units) to the all-fresh and rail edges and the
integer square root of the query length. The explicit additive
constants matter at the edges. No limits on one fixed orbit are
inferred.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Breakwater
open Survey Surf Winding

def Root (N r : Nat) : Prop := r*r≤N ∧ N<(r+1)*(r+1)

def scale (B N r : Nat) := min (N-2*B) (min ((8*B-N)/11) r)

variable {N B V S r : Nat}

theorem canonical (N : Nat) : Root N (Nat.sqrt N) :=
  ⟨Nat.sqrt_le N,Nat.lt_succ_sqrt N⟩

theorem binomial (a b x : Nat) :
    (a*x+b)*(a*x+b)=a*(a*(x*x))+(a*b)*x+(a*b)*x+b*b := by
  rw [Nat.add_mul,Nat.mul_add (a*x),Nat.mul_add b,Nat.mul_assoc a x (a*x),
    Nat.mul_left_comm x a x,Nat.mul_comm b (a*x),Nat.mul_assoc a x b,
    Nat.mul_comm x b,Nat.mul_assoc a b x]
  omega

theorem sqrt_upper (hr : Root N r) (hs : 2*((S-8)*(S-8))≤215*N+730) :
    S≤11*r+29 := by
  have hn := hr.2
  rw [Nat.succ_mul r (r+1),Nat.mul_succ r r] at hn
  apply Nat.le_of_not_gt
  intro h
  have hl : 11*r+22≤S-8 := by omega
  have hm := Nat.mul_le_mul hl hl
  rw [binomial] at hm
  omega

theorem sqrt_lower (hr : Root N r) (hs : 6*N<27*(S*S)+86*S+195) :
    r≤3*S+5 := by
  have hn := hr.1
  apply Nat.le_of_not_gt
  intro h
  have hl : 3*S+6≤r := by omega
  have hm := Nat.mul_le_mul hl hl
  rw [binomial] at hm
  omega

theorem boundaries (lo : 2*B≤N) (hi : N≤8*B) (hv : Wins B N V) :
    let S := excess N B V
    3*V=2*N+2*B+S ∧ S≤N-2*B ∧ 11*S≤8*B-N+69 ∧
      2*((S-8)*(S-8))≤215*N+730 := by
  have hh := basic lo hi hv
  have ht := Jetty.upper hv
  unfold Jetty.cap at ht
  refine ⟨?_,?_,?_,hv.upper⟩
  all_goals dsimp only [excess];omega

theorem order (lo : 2*B≤N) (hi : N≤8*B) (hr : Root N r) (hv : Wins B N V) :
    let S := excess N B V
    let H := scale B N r
    H≤3*S+5 ∧ S≤11*H+29 := by
  obtain ⟨he,hl,hu,hs⟩ := boundaries lo hi hv
  have hh := sqrt_upper hr hs
  dsimp only [scale]
  constructor
  · rcases alternatives lo hi hv with hn|ht|hm
    · omega
    · omega
    have := sqrt_lower hr hm
    omega
  omega

theorem joint (B N : Nat) (lo : 2*B≤N) (hi : N≤8*B) :
    ∃ V r S, Wins B N V ∧ Root N r ∧ 3*V=2*N+2*B+S ∧
      scale B N r≤3*S+5 ∧ S≤11*scale B N r+29 := by
  obtain ⟨V,hv⟩ := best B N
  exact ⟨V,Nat.sqrt N,excess N B V,hv,canonical N,(boundaries lo hi hv).1,
    order lo hi (canonical N) hv⟩

theorem measured (lo : 2*B≤N) (hi : N≤8*B) (hv : Wins B N V) :
    let S := excess N B V
    let H := scale B N (Nat.sqrt N)
    H≤3*S+5 ∧ S≤11*H+29 := order lo hi (canonical N) hv

#print axioms canonical
#print axioms measured
#print axioms sqrt_upper
#print axioms sqrt_lower
#print axioms boundaries
#print axioms order
#print axioms joint
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Breakwater
