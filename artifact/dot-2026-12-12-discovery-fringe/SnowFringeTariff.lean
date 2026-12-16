import SnowFringeFamily
import SnowDual

/-!
# Optimal support of the enlarged quadratic family

The converse in all_tests checks only this particular set of
physical experiments. Arbitrary finite trajectories may impose
additional inequalities.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin.Fringe

def Test (p q a C : Nat) :=
  ∀ B D : Nat, D*D≤8*B+2*D+3 → q*(2*B+D)≤p*(2*B+D)+a*B+C

variable {B D j k u d p q a C : Nat}

theorem tangent (h : D*D≤8*B+2*D+3) (j : Nat) :
    j*D≤B+2*(j*j)+j := by
  have hg : (D-1)*(D-1)≤4*(2*B+1)+1 := by
    by_cases hd : D=0
    · simp [hd]
    have hx : (D-1+1)*(D-1+1)≤8*B+2*D+3 := by
      rwa [Nat.sub_add_cancel (by omega : 1≤D)]
    rw [Nat.mul_succ (D-1+1) (D-1),Nat.succ_mul (D-1) (D-1)] at hx
    omega
  have hh := Dual.tangent hg (2*j)
  rw [Nat.mul_assoc 2 j (D-1),double_sq] at hh
  have hc := Nat.mul_le_mul_left j (show D≤D-1+1 by omega)
  rw [Nat.mul_succ] at hc
  omega

theorem optimize (h : D*D≤8*B+2*D+3) (hl : d*k≤u) (hu : u≤d*(k+1)) :
    u*D+d*(2*(k*(k+1)))≤d*B+u*(4*k+3) := by
  rcases Nat.le_total D (4*k+3) with hd|hd
  · have ha : k*D+2*(k*(k+1))≤B+k*(4*k+3) := by
      have := tangent h k
      rw [Nat.mul_succ k k,Nat.mul_add k (4*k) 3,Nat.mul_left_comm k 4]
      omega
    have hm := Nat.mul_le_mul_left d ha
    rw [Nat.mul_add,Nat.mul_add d B,←Nat.mul_assoc d k D,
      ←Nat.mul_assoc d k (4*k+3)] at hm
    have hc := Nat.mul_le_mul_left (u-d*k) hd
    rw [Nat.sub_mul,Nat.sub_mul] at hc
    have := Nat.mul_le_mul_right D hl
    have := Nat.mul_le_mul_right (4*k+3) hl
    omega
  · have ha : (k+1)*D+2*(k*(k+1))≤B+(k+1)*(4*k+3) := by
      have hg := tangent h (k+1)
      rw [Nat.succ_mul k (k+1),Nat.mul_succ k k] at hg
      rw [Nat.mul_succ k k,Nat.succ_mul k (4*k+3),
        Nat.mul_add k (4*k) 3,Nat.mul_left_comm k 4]
      omega
    have hm := Nat.mul_le_mul_left d ha
    rw [Nat.mul_add,Nat.mul_add d B,←Nat.mul_assoc d (k+1) D,
      ←Nat.mul_assoc d (k+1) (4*k+3)] at hm
    have hc := Nat.mul_le_mul_left (d*(k+1)-u) hd
    rw [Nat.sub_mul,Nat.sub_mul] at hc
    have := Nat.mul_le_mul_right D hu
    have := Nat.mul_le_mul_right (4*k+3) hu
    omega

theorem vertex (k : Nat) :
    (4*k+3)*(4*k+3)=8*(2*(k*(k+1)))+2*(4*k+3)+3 := by
  rw [Nat.add_mul,Nat.mul_add (4*k),Nat.mul_assoc 4 k (4*k),
    Nat.mul_left_comm k 4,Nat.mul_comm (4*k) 3,Nat.mul_succ k k]
  omega

private theorem convert (hq : q=p+u) (ha : a=2*u+d) :
    q*(2*B+D)≤p*(2*B+D)+a*B+C ↔ u*D≤d*B+C := by
  rw [hq,ha,Nat.add_mul,Nat.add_mul (2*u),Nat.mul_add u (2*B),
    Nat.mul_left_comm u 2,Nat.mul_assoc 2 u B]
  omega

theorem exact_test (hp : p<q) (ha : 2*(q-p)<a) :
    Test p q a C ↔
      let u := q-p
      let d := a-2*u
      let k := u/d
      u*(4*k+3)≤d*(2*(k*(k+1)))+C := by
  let u := q-p
  let d := a-2*u
  let k := u/d
  have hg : 0<d := by unfold d u;omega
  have := Nat.div_add_mod u d
  have := Nat.mod_lt u hg
  have hl : d*k≤u := by unfold k;omega
  have hu : u≤d*(k+1) := by unfold k;rw [Nat.mul_succ];omega
  have hx : q=p+u := by unfold u;omega
  have hy : a=2*u+d := by unfold u d;omega
  change Test p q a C ↔ u*(4*k+3)≤d*(2*(k*(k+1)))+C
  constructor
  · intro h
    exact (convert hx hy).mp (h _ _ (Nat.le_of_eq (vertex k)))
  · intro h B D hr
    apply (convert hx hy).mpr
    have := optimize hr hl hu
    omega

theorem strict_test (h : Test p q a C) (hp : p<q) : 2*(q-p)<a := by
  apply Nat.lt_of_not_ge
  intro ha
  let u := q-p
  let D := C+1
  have hx : Test p q (2*u) C := by
    intro B r hr
    exact Nat.le_trans (h B r hr)
      (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right B ha)) (Nat.le_refl _))
  have ht := (convert (u:=u) (d:=0) (C:=C) (show q=p+u by unfold u;omega) rfl).mp
    (hx (D*D) D (by omega))
  have hu := Nat.mul_le_mul_right D (show 1≤u by unfold u;omega)
  rw [Nat.zero_mul] at ht
  unfold D at ht hu
  omega

theorem all_tests :
    Test p q a C ↔ q≤p ∨ (2*(q-p)<a ∧
      (let u := q-p
       let d := a-2*u
       let k := u/d
       u*(4*k+3)≤d*(2*(k*(k+1)))+C)) := by
  by_cases hp : q≤p
  · refine ⟨fun _ => .inl hp,?_⟩
    intro _ B D _
    have := Nat.mul_le_mul_right (2*B+D) hp
    omega
  have hl : p<q := by omega
  constructor
  · intro h
    have ha := strict_test h hl
    exact .inr ⟨ha,(exact_test hl ha).mp h⟩
  · rintro (hc|⟨ha,h⟩)
    · contradiction
    exact (exact_test hl ha).mpr h

theorem necessary (h : Price p q a C) : Test p q a C := by
  intro B D hd
  obtain ⟨f,hf,hb,_,_,hv,_⟩ := quadratic hd
  have := h f hf (2*B+D)
  rwa [hb,hv] at this

#print axioms tangent
#print axioms optimize
#print axioms vertex
#print axioms all_tests
#print axioms necessary
end LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin.Fringe
