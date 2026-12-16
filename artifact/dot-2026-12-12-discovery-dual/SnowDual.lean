import SnowTangents

/-!
# One exact inequality for the whole spiral family

The reverse direction below only prices this family. It is not
a sufficient condition for arbitrary finite initial colorings.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Spiral.Dual

def Test (p q a C : Nat) :=
  ∀ B r : Nat, r*r≤4*B+1 →
    q*(2*B+3+r)≤p*(2*B+3+r)+a*B+C

def Peak (u d B r : Nat) : Prop :=
  r*r≤4*B+1 ∧ ∀ i j, j*j≤4*i+1 → u*j+d*B≤d*i+u*r

variable {B r p q a C k u d : Nat}

theorem peak (hl : d*k≤u) (hu : u≤d*(k+1)) :
    Peak u d (k*(k+1)) (2*k+1) :=
  ⟨Nat.le_of_eq (touches k),fun _ _ h => maximize h hl hu⟩

theorem even_peak (d k : Nat) : Peak (d*k) d (k*k) (2*k) := by
  constructor
  · rw [Nat.mul_assoc 2 k (2*k),Nat.mul_left_comm k 2]
    omega
  intro i j hj
  have hs := Nat.mul_le_mul_left d (tangent hj k)
  rw [Nat.mul_add] at hs
  rw [Nat.mul_assoc d k j,Nat.mul_assoc d k (2*k),Nat.mul_left_comm k 2,
    Nat.mul_left_comm d 2]
  omega

/-- A positive integral ratio has at least three maximizers. -/
theorem integral (d k : Nat) :
    Peak (d*(k+1)) d (k*(k+1)) (2*k+1) ∧
    Peak (d*(k+1)) d ((k+1)*(k+1)) (2*(k+1)) ∧
    Peak (d*(k+1)) d ((k+1)*(k+1+1)) (2*(k+1)+1) :=
  ⟨peak (Nat.mul_le_mul_left d (Nat.le_succ k)) (Nat.le_refl _),
    even_peak d (k+1),
    peak (Nat.le_refl _) (Nat.mul_le_mul_left d (Nat.le_succ (k+1)))⟩

private theorem convert (hq : q=p+u) (ha : a=2*u+d) :
    q*(2*B+3+r)≤p*(2*B+3+r)+a*B+C ↔ u*(3+r)≤d*B+C := by
  rw [hq,ha,Nat.add_mul,Nat.add_mul (2*u),Nat.add_assoc (2*B) 3 r,
    Nat.mul_add u (2*B),Nat.mul_left_comm u 2,Nat.mul_assoc 2 u B]
  omega

theorem family_iff (hq : q=p+u) (ha : a=2*u+d) (hl : d*k≤u) (hu : u≤d*(k+1)) :
    Test p q a C ↔ u*(2*k+4)≤d*(k*(k+1))+C := by
  rw [show 2*k+4=3+(2*k+1) by omega]
  constructor
  · intro h
    exact (convert hq ha).mp (h _ _ (Nat.le_of_eq (touches k)))
  · intro h B r hr
    apply (convert hq ha).mpr
    rw [Nat.mul_add u 3] at h ⊢
    have := maximize hr hl hu
    omega

theorem exact_test (hp : p<q) (ha : 2*(q-p)<a) :
    Test p q a C ↔
      let u := q-p
      let d := a-2*u
      let k := u/d
      u*(2*k+4)≤d*(k*(k+1))+C := by
  let u := q-p
  let d := a-2*u
  have hg : 0<d := by unfold d u;omega
  have := Nat.div_add_mod u d
  have := Nat.mod_lt u hg
  exact family_iff (u:=u) (d:=d) (k:=u/d) (by unfold u;omega)
    (by unfold d u;omega) (by omega) (by rw [Nat.mul_succ];omega)

theorem strict_test (h : Test p q a C) (hp : p<q) : 2*(q-p)<a := by
  apply Nat.lt_of_not_ge
  intro ha
  let u := q-p
  let k := C+1
  have hx : Test p q (2*u) C := by
    intro B r hr
    exact Nat.le_trans (h B r hr)
      (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right B ha)) (Nat.le_refl _))
  have ht := (convert (u:=u) (d:=0) (C:=C) (show q=p+u by unfold u;omega) rfl).mp
    (hx _ _ (Nat.le_of_eq (touches k)))
  have hu := Nat.mul_le_mul_right (3+(2*k+1)) (show 1≤u by unfold u;omega)
  rw [Nat.one_mul] at hu
  rw [Nat.zero_mul] at ht
  unfold k at hu ht
  omega

theorem all_tests :
    Test p q a C ↔ q≤p ∨ (2*(q-p)<a ∧
      (let u := q-p
       let d := a-2*u
       let k := u/d
       u*(2*k+4)≤d*(k*(k+1))+C)) := by
  by_cases hp : q≤p
  · refine ⟨fun _ => .inl hp,?_⟩
    intro _ B r _
    have := Nat.mul_le_mul_right (2*B+3+r) hp
    omega
  have hl : p<q := by omega
  constructor
  · intro h
    have ha := strict_test h hl
    exact .inr ⟨ha,(exact_test hl ha).mp h⟩
  · rintro (hc|⟨ha,h⟩)
    · contradiction
    exact (exact_test hl ha).mpr h

theorem needed (h : Price p q a C) (hp : p<q) :
    2*(q-p)<a ∧
      (let u := q-p
       let d := a-2*u
       let k := u/d
       u*(2*k+4)≤d*(k*(k+1))+C) := by
  have hs := strict h hp
  have ha : 2*(q-p)<a := by omega
  exact ⟨ha,(exact_test hp ha).mp (fun _ _ hr => obstruction h hr)⟩

#print axioms peak
#print axioms even_peak
#print axioms integral
#print axioms family_iff
#print axioms exact_test
#print axioms strict_test
#print axioms all_tests
#print axioms needed
end LangtonsAnt.Oblique.Clock.Snow.Spiral.Dual
