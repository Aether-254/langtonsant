import SnowTwinTies

/-!
# The exact two-arm obstruction for a universal discovery price

This is an equivalence only for the stated witness family, and
a necessary condition for all finite boards.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin.Tariff

def Test (p q a C : Nat) :=
  ∀ B D : Nat, D*D≤8*B+2*D → q*(2*B+D)≤p*(2*B+D)+a*B+C

variable {p q a C B D k u d : Nat}

private theorem convert (hq : q=p+u) (ha : a=2*u+d) :
    q*(2*B+D)≤p*(2*B+D)+a*B+C ↔ (2*u)*D≤d*(2*B)+2*C := by
  rw [hq,ha,Nat.add_mul,Nat.add_mul (2*u),Nat.mul_add u (2*B),
    Nat.mul_left_comm u 2,Nat.mul_assoc 2 u B,Nat.mul_assoc 2 u D,
    Nat.mul_left_comm d 2]
  omega

theorem family_iff (hq : q=p+u) (ha : a=2*u+d)
    (hl : d*k≤2*u) (hu : 2*u≤d*(k+1)) :
    Test p q a C ↔ 4*u*(k+1)≤d*(k*(k+1))+2*C := by
  have hh := cusp hl hu
  have hm : (2*u)*(2*k+2)=4*u*(k+1) := by
    rw [show 2*k+2=2*(k+1) by omega,Nat.mul_left_comm (2*u) 2,
      Nat.mul_assoc 2 u (k+1),Nat.mul_assoc 4 u (k+1)]
    omega
  constructor
  · intro h
    have ht := (convert hq ha).mp (h _ _ hh.1)
    rwa [hm,twice] at ht
  · intro h B D hr
    apply (convert hq ha).mpr
    have hg := hh.2 _ _ hr
    rw [hm,twice] at hg
    omega

theorem exact_test (hp : p<q) (ha : 2*(q-p)<a) :
    Test p q a C ↔
      let u := q-p
      let d := a-2*u
      let k := 2*u/d
      4*u*(k+1)≤d*(k*(k+1))+2*C := by
  let u := q-p
  let d := a-2*u
  have hg : 0<d := by unfold d u;omega
  have := Nat.div_add_mod (2*u) d
  have := Nat.mod_lt (2*u) hg
  exact family_iff (u:=u) (d:=d) (k:=2*u/d) (by unfold u;omega)
    (by unfold d u;omega) (by omega) (by rw [Nat.mul_succ];omega)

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
  have hu := Nat.mul_le_mul_right D (show 2≤2*u by unfold u;omega)
  rw [Nat.zero_mul] at ht
  unfold D at ht hu
  omega

theorem all_tests :
    Test p q a C ↔ q≤p ∨ (2*(q-p)<a ∧
      (let u := q-p
       let d := a-2*u
       let k := 2*u/d
       4*u*(k+1)≤d*(k*(k+1))+2*C)) := by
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

theorem obstruction (h : Price p q a C) : Test p q a C := by
  intro B D hh
  obtain ⟨f,hf,hb,_,_,hv,_⟩ := realized hh
  have := h f hf (2*B+D)
  rwa [hb,hv] at this

theorem needed (h : Price p q a C) (hp : p<q) :
    2*(q-p)<a ∧
      (let u := q-p
       let d := a-2*u
       let k := 2*u/d
       4*u*(k+1)≤d*(k*(k+1))+2*C) :=
  (all_tests.mp (obstruction h)).resolve_left (by omega)

#print axioms family_iff
#print axioms exact_test
#print axioms strict_test
#print axioms all_tests
#print axioms obstruction
#print axioms needed
end LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin.Tariff
