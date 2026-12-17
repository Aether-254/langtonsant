import SnowHarbor

/-!
# Square-root lower excess at every sufficiently large scale

No choice of parity or divisibility of m is needed. The cutoff
is deliberately conservative: it makes the lower budget condition
the only one relevant when choosing the largest affordable k.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Surf
open Survey Winding

def need (k : Nat) := 3*(k*k)+k+12

def excess (N B V : Nat) := 3*V-(2*N+2*B)

variable {x m b t k : Nat}

theorem largest (hx : 12≤x) :
    ∃ k, need k≤x ∧ x<need (k+1) ∧ ∀ j, need j≤x → j≤k := by
  have hb : ∃ j : Nat, x<need j := by
    refine ⟨x,?_⟩
    unfold need
    omega
  obtain ⟨j,hj,hm⟩ := exists_first_nat (fun j => x<need j) hb
  cases j with
  | zero =>
    change x<12 at hj
    omega
  | succ k =>
    refine ⟨k,Nat.le_of_not_lt (hm k (by omega)),hj,?_⟩
    intro y hy
    apply Nat.le_of_not_gt
    intro he
    have hk : k+1≤y := he
    have hs := Nat.mul_le_mul hk hk
    change x<need (k+1) at hj
    unfold need at hj hy
    omega

theorem room (hk : need k≤m*x) (hm : 121*x≤m) : 11*k≤m := by
  have hh := Nat.mul_le_mul_left m hm
  rw [Nat.mul_left_comm m 121 x] at hh
  have hu : (11*k)*(11*k)≤m*m := by
    rw [Nat.mul_assoc 11 k,Nat.mul_left_comm k 11 k]
    unfold need at hk
    omega
  apply Nat.le_of_not_gt
  intro he
  have ht := Nat.mul_le_mul (show m+1≤11*k from he) (show m+1≤11*k from he)
  rw [Nat.succ_mul m (m+1),Nat.mul_succ m m] at ht
  omega

theorem rise (hk : x<need (k+1)) {S : Nat} (hs : k≤S) :
    x<3*(S*S)+7*S+16 := by
  have hh := Nat.mul_le_mul hs hs
  unfold need at hk
  rw [Nat.succ_mul k (k+1),Nat.mul_succ k k] at hk
  omega

theorem all_scales (lo : 2*b<t) (hi : t<8*b) (hm : 121*(t-2*b)≤m) :
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=m*b ∧
      let S := excess (m*t) (m*b) (reach f.toState (m*t))
      m*(t-2*b)<3*(S*S)+7*S+16 := by
  have hx := Nat.mul_le_mul_left m (show 1≤t-2*b by omega)
  rw [Nat.mul_one] at hx
  obtain ⟨k,hk,hu,_⟩ := largest (show 12≤m*(t-2*b) by omega)
  have hr := room hk hm
  have hh := Nat.mul_le_mul_left m (show t+1≤8*b from hi)
  rw [Nat.mul_succ,Nat.mul_left_comm m 8 b] at hh
  have he : 2*(m*b)+m*(t-2*b)=m*t := by
    rw [←Nat.mul_left_comm m 2 b,←Nat.mul_add,Nat.add_sub_of_le (Nat.le_of_lt lo)]
  obtain ⟨f,_,hd,hb,_,_,_,_,hv⟩ :=
    Harbor.lift k (m*b) (m*t) (by unfold need at hk;omega) (by omega)
  refine ⟨f,hd,hb,?_⟩
  apply rise hu
  unfold excess
  omega

#print axioms largest
#print axioms room
#print axioms rise
#print axioms all_scales
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Surf

/-!
# Two-sided bounds for the maximum over exact-B starts

A maximum is attained since the query count bounds all the
objectives and the set of starts is nonempty. This does not
select a single starting state for more than one problem size.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Surf
open Survey Winding

def Wins (B N V : Nat) : Prop :=
  (∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧ reach f.toState N=V) ∧
    ∀ f : FiniteState, f.black.Nodup → f.black.length=B → reach f.toState N≤V

theorem best (B N : Nat) : ∃ V, Wins B N V := by
  let P := fun r => ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧
    N-reach f.toState N=r
  obtain ⟨g,hg,hb,_⟩ := Harbor.lower B 0 (by omega)
  have hx : ∃ r, P r := ⟨_,g,hg,hb,rfl⟩
  obtain ⟨r,⟨f,hf,he,hr⟩,hm⟩ := exists_first_nat P hx
  refine ⟨reach f.toState N,⟨f,hf,he,rfl⟩,?_⟩
  intro u hu hl
  have ht := size u.toState N
  have hv : r≤N-reach u.toState N := by
    apply Nat.le_of_not_gt
    intro hn
    exact hm _ hn ⟨u,hu,hl,rfl⟩
  omega

variable {m b t V S N B : Nat}

theorem Wins.upper (hv : Wins B N V) :
    let S := excess N B V
    2*((S-8)*(S-8))≤215*N+730 := by
  obtain ⟨⟨f,_,hb,he⟩,_⟩ := hv
  subst V
  have hi := charge (s:=f.toState) (ps:=f.black) (fun _ h => of_decide_eq_true h) N
  have hv := size f.toState N
  let v := reach f.toState N
  let D := (2*(white f.toState N:Int)-(v:Int)).natAbs
  have hl : excess N B v-8≤D-2*(N-v)-8 := by unfold excess D v;omega
  have hu := Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hl hl))
    (Rebate.square f.toState N)
  unfold v at hu
  dsimp only
  omega

theorem Wins.lower (lo : 2*b<t) (hi : t<8*b) (hm : 121*(t-2*b)≤m)
    (hv : Wins (m*b) (m*t) V) :
    let S := excess (m*t) (m*b) V
    m*(t-2*b)<3*(S*S)+7*S+16 := by
  obtain ⟨f,hf,hb,hl⟩ := all_scales lo hi hm
  have hs : excess (m*t) (m*b) (reach f.toState (m*t))≤excess (m*t) (m*b) V := by
    have := hv.2 f hf hb
    unfold excess
    omega
  have := Nat.mul_le_mul hs hs
  dsimp only at hl ⊢
  omega

theorem compress {x : Nat} (hx : 121≤x) (h : x<3*(S*S)+7*S+16) :
    x≤5*(S*S) := by
  have hs : 5≤S := by
    apply Nat.le_of_not_gt
    intro hn
    have := Nat.mul_le_mul (show S≤4 by omega) (show S≤4 by omega)
    omega
  have := Nat.mul_le_mul_right S hs
  omega

theorem absorb (hn : 140≤N) (h : 2*((S-8)*(S-8))≤215*N+730) : S*S≤128*N := by
  let Z := S-8
  have hs : S≤Z+8 := by unfold Z;omega
  have hl := Nat.mul_le_mul hs hs
  rw [Nat.add_mul,Nat.mul_add Z,Nat.mul_add 8,Nat.mul_comm Z 8] at hl
  have hh := Fare.product Z 64
  rw [Nat.mul_comm Z 64] at hh
  change 2*(Z*Z)≤215*N+730 at h
  omega

theorem square_root (lo : 2*b<t) (hi : t<8*b) (hm : 121*(t-2*b)≤m)
    (hv : Wins (m*b) (m*t) V) :
    let S := excess (m*t) (m*b) V
    m*(t-2*b)≤5*(S*S) ∧ S*S≤128*(m*t) := by
  have h₁ := Nat.mul_le_mul_left m (show 1≤t-2*b by omega)
  have h₂ := Nat.mul_le_mul_left m (show 2≤t by omega)
  rw [Nat.mul_one] at h₁
  rw [Nat.mul_comm m 2] at h₂
  exact ⟨compress (by omega) (hv.lower lo hi hm),absorb (by omega) hv.upper⟩

#print axioms best
#print axioms Wins.upper
#print axioms Wins.lower
#print axioms square_root
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Surf
