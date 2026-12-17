import SnowPierRail
import SnowBreakwater

/-!
# Inverting the two-arm bound

Put x=N−2B and y=8B−N, assuming 2B≤N≤8B. For a maximal
trajectory with a repeated query let S=3V−2N−2B and
m=floor((S+6)/2). Balanced arms of combined depth m cost at
most (m²+1)/2 marks. Either a bare splice gives an all-fresh
contradiction, or the rail can be rounded to an endpoint between
N−1 and N+4. The latter loses at most four units of surplus.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Sounding
open Survey Surf

variable {B N V i j m : Nat}

theorem balance (m : Nat) : ∃ i j, i+j=m ∧ 2*(i*i+j*j)≤m*m+1 := by
  let k := m/2
  rcases (show m=2*k ∨ m=2*k+1 by unfold k;omega) with he|he
  · refine ⟨k,k,by omega,?_⟩
    rw [he,Nat.mul_assoc 2 k,Nat.mul_left_comm k 2 k]
    omega
  refine ⟨k,k+1,by omega,?_⟩
  rw [he,Nat.succ_mul k (k+1),Nat.mul_succ k k,
    Nat.succ_mul (2*k) (2*k+1),Nat.mul_succ (2*k) (2*k),
    Nat.mul_assoc 2 k,Nat.mul_left_comm k 2 k]
  omega

theorem bare (hn : V<N) (hv : Wins B N V) (ht : N≤2*B+2*m+1) :
    2*B<m*m := by
  obtain ⟨i,j,he,hb⟩ := balance m
  apply Nat.lt_of_not_ge
  intro ha
  obtain ⟨f,hd,hm,_,_,hh,_⟩ :=
    Spiral.Twin.odd (B:=B) (k:=i) (l:=j) (by omega)
  have := Jetty.approach hv (2*B+2*(i+j)+1) (2*B+2*(i+j)+1) ⟨f,hd,hm,hh⟩
  omega

theorem rounded (hx : 2*B+2*m+2≤N) (hb : N+3*(m*m)+8≤8*B+2*m) :
    ∃ f : FiniteState, ∃ n, f.black.Nodup ∧ f.black.length=B ∧
      N≤n+1 ∧ n≤N+4 ∧ 3*reach f.toState n=2*n+2*B+2*m ∧
      2*N+2*B+2*m≤3*reach f.toState N+4 := by
  let l := (N-(2*B+2*m+2))/6
  have hl : 2*B+2*m+2+6*l≤N ∧ N≤2*B+2*m+7+6*l := by
    unfold l
    omega
  obtain ⟨i,j,he,hh⟩ := balance m
  let C := B-(i*i+l+2)
  have hc : i*i+C+l+2=B ∧ j*j≤C := by unfold C;omega
  obtain ⟨f,hd,hf,_,ht,_⟩ := Pier.span (i:=i) (Nat.le_refl (i*i)) (j:=j) hc.2 l
  rw [hc.1] at hf ht
  rw [he] at ht
  let n := 2*B+6*l+2*m+6
  have hi := Harbor.truncate f.toState N n
  refine ⟨f,n,hd,hf,?_,?_,ht,?_⟩
  all_goals unfold n at *;omega

theorem short (lo : 2*B≤N) (hn : V<N) (hv : Wins B N V)
    (ht : N≤2*B+2*m+1) : 8*B+2*m≤N+3*(m*m)+7 := by
  let k := (N-2*B)/2
  have hh : k≤m ∧ 2*B+2*k≤N ∧ N≤2*B+2*k+1 := by unfold k;omega
  have hb := bare hn hv hh.2.2
  by_cases he : k=m
  · rw [he] at hb
    omega
  have hi : k+1≤m := by omega
  have h₁ := Nat.mul_le_mul hi hi
  have h₂ := Nat.mul_le_mul_right m hi
  rw [Nat.succ_mul k (k+1),Nat.mul_succ k k] at h₁
  rw [Nat.succ_mul k m] at h₂
  have h₃ := Nat.mul_le_mul_left k (show k≤m by omega)
  omega

theorem obstruction (lo : 2*B≤N) (hn : V<N) (hv : Wins B N V)
    (hs : excess N B V+5≤2*m) : 8*B+2*m≤N+3*(m*m)+7 := by
  by_cases ht : N≤2*B+2*m+1
  · exact short lo hn hv ht
  apply Nat.le_of_not_gt
  intro hb
  obtain ⟨f,_,hd,hm,_,_,_,hh⟩ :=
    rounded (B:=B) (N:=N) (m:=m) (by omega) (by omega)
  have := hv.2 f hd hm
  unfold excess at hs
  omega

theorem inverse (lo : 2*B≤N) (hi : N≤8*B) (hn : V<N) (hv : Wins B N V) :
    let S := excess N B V
    4*(8*B-N)≤3*(S*S)+32*S+112 := by
  let S := excess N B V
  let m := (S+6)/2
  have hc : S+5≤2*m ∧ 2*m≤S+6 := by unfold m;omega
  have hh := obstruction lo hn hv hc.1
  have hs := Nat.mul_le_mul hc.2 hc.2
  rw [Nat.mul_assoc 2 m,Nat.mul_left_comm m 2 m,Nat.add_mul,
    Nat.mul_add S,Nat.mul_add 6,Nat.mul_comm S 6] at hs
  change 4*(8*B-N)≤3*(S*S)+32*S+112
  rcases (show 2*m=S+5 ∨ 2*m=S+6 by omega) with h|h
  · have he : (2*m)*(2*m)=(S+5)*(S+5) := by rw [h]
    rw [Nat.mul_assoc 2 m,Nat.mul_left_comm m 2 m,Nat.add_mul,
      Nat.mul_add S,Nat.mul_add 5,Nat.mul_comm S 5] at he
    omega
  omega

#print axioms balance
#print axioms bare
#print axioms rounded
#print axioms short
#print axioms obstruction
#print axioms inverse
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Sounding

/-!
# The sharp leading threshold for the inverse estimate

For a universal statement the condition V < N is essential.
In particular we cannot test only a family of constructed
*nonoptimal* witnesses. To force this strict inequality for
the sharpness family we invoke the independent all-fresh
winding obstruction. The constructions in the other direction
show that equality in the leading coefficient requires a
remainder larger than a constant.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Sounding
open Survey Surf

def Law (q a C : Nat) : Prop :=
  ∀ B N V : Nat, 2*B≤N → N≤8*B → V<N → Wins B N V →
    let S := excess N B V
    4*q*(8*B-N) ≤ a*(S*S)+C

variable {B N V S j q a C : Nat}

theorem absorb (hs : 4*(8*B-N)≤3*(S*S)+32*S+112) (ha : 3*q<a) :
    4*q*(8*B-N)≤a*(S*S)+(256*(q*q)+112*q) := by
  have hh := Nat.mul_le_mul_left q hs
  rw [Nat.mul_left_comm q 4,Nat.mul_add q,Nat.mul_add q,
    Nat.mul_left_comm q 3,Nat.mul_left_comm q 32,Nat.mul_comm q 112] at hh
  have ht := Winding.Fare.product (16*q) S
  rw [Nat.mul_assoc 16 q S,Nat.mul_assoc 16 q (16*q),
    Nat.mul_left_comm q 16 q] at ht
  have hu := Nat.mul_le_mul_right (S*S) (show 3*q+1≤a from ha)
  rw [Nat.succ_mul,Nat.mul_assoc 3 q (S*S)] at hu
  rw [Nat.mul_assoc 4]
  omega

theorem paid (ha : 3*q<a) : Law q a (256*(q*q)+112*q) := by
  intro B N V lo hi hn hv
  exact absorb (inverse lo hi hn hv) ha

theorem obstruction_marks (he : N=2*B+4*j) (hb : B+2*j+4=2*(j*j))
    (hv : Wins B N V) : V<N := by
  obtain ⟨f,_,hl,ht⟩ := hv.1
  have hn := Winding.size f.toState N
  apply Nat.lt_of_not_ge
  intro hg
  have hh := Winding.Compass.finite f (N:=N) (by omega)
  have h : Winding.Compass.excess f N=4*j := by
    unfold Winding.Compass.excess
    omega
  dsimp only at hh
  rw [h,Nat.mul_assoc 4 j (4*j),Nat.mul_left_comm j 4 j] at hh
  omega

theorem obstruction_gap (hj : 3≤j) (he : N=2*B+4*j) (hb : B+2*j+4=2*(j*j))
    (hn : V<N) :
    let S := excess N B V
    3*(S*S)+8*j ≤ 4*(8*B-N)+123 := by
  let d := 4*j-3
  have hd : d+3=4*j := by unfold d;omega
  have hs : excess N B V≤d := by unfold excess;omega
  have ht := Nat.mul_le_mul hs hs
  have hh : (d+3)*(d+3)=(4*j)*(4*j) := by rw [hd]
  rw [Nat.add_mul,Nat.mul_add d,Nat.mul_add 3,Nat.mul_comm d 3,
    Nat.mul_assoc 4 j (4*j),Nat.mul_left_comm j 4 j] at hh
  dsimp only
  omega

theorem edge (j : Nat) (hj : 3≤j) :
    ∃ B N V, B+2*j+4=2*(j*j) ∧ N=2*B+4*j ∧
      2*B≤N ∧ N≤8*B ∧ V<N ∧ Wins B N V ∧
      let S := excess N B V
      3*(S*S)+8*j≤4*(8*B-N)+123 := by
  let B := 2*(j*j)-(2*j+4)
  let N := 2*B+4*j
  have hh := Nat.mul_le_mul_right j hj
  have hb : B+2*j+4=2*(j*j) := by unfold B;omega
  obtain ⟨V,hv⟩ := best B N
  have hn := obstruction_marks (N:=N) (j:=j) rfl hb hv
  refine ⟨B,N,V,hb,rfl,?_,?_,hn,hv,obstruction_gap hj rfl hb hn⟩
  all_goals unfold N;omega

theorem necessary (h : Law q a C) (hq : 0<q) : 3*q<a := by
  apply Nat.lt_of_not_ge
  intro ha
  obtain ⟨B,N,V,_,_,lo,hi,hn,hv,hh⟩ := edge (C+124) (by omega)
  let S := excess N B V
  have hs : 3*(S*S)+(C+1)≤4*(8*B-N) := by
    change 3*(S*S)+8*(C+124)≤4*(8*B-N)+123 at hh
    omega
  have ht := Nat.mul_le_mul_left q hs
  rw [Nat.mul_add q,Nat.mul_left_comm q 3,Nat.mul_left_comm q 4] at ht
  have hu := Nat.mul_le_mul_right (S*S) ha
  rw [Nat.mul_assoc] at hu
  have hh := Nat.mul_le_mul_right (C+1) (show 1≤q from hq)
  rw [Nat.one_mul] at hh
  have he : 4*q*(8*B-N)≤a*(S*S)+C := h B N V lo hi hn hv
  rw [Nat.mul_assoc 4] at he
  omega

theorem threshold (q a : Nat) :
    (∃ C : Nat, Law q a C) ↔ q=0 ∨ 3*q<a := by
  constructor
  · rintro ⟨C,h⟩
    by_cases hq : q=0
    · exact .inl hq
    exact .inr (necessary h (by omega))
  rintro (rfl|ha)
  · exact ⟨0,by unfold Law;simp⟩
  exact ⟨_,paid ha⟩

#print axioms absorb
#print axioms paid
#print axioms obstruction_marks
#print axioms obstruction_gap
#print axioms edge
#print axioms necessary
#print axioms threshold
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Sounding
