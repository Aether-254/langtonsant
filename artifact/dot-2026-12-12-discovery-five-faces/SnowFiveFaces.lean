import SnowSpiral
import SnowSquare
import SnowDiagram
import SnowEnvelope

/-!
# Five affine discovery tests

The slope obstruction comes from a train whose length depends
on C. The remaining four tests use exactly zero, one or two
initial black cells. These are actual finite trajectories,
not just arithmetically admissible pairs.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Five
open Survey
variable {p q a C : Nat}

def Test (p q a C : Nat) (f : FiniteState) (n : Nat) :=
  q*reach f.toState n≤p*n+a*f.black.length+C

def Cards (p q a C : Nat) :=
  Test p q a C (train (C+1)) (8*(C+1)) ∧
  Test p q a C finiteBlank 4 ∧ Test p q a C finiteBlank 8 ∧
  Test p q a C notch 11 ∧ Test p q a C Square.hook 10

def Faces (p q a C : Nat) :=
  6*q≤8*p+a ∧ 4*q≤4*p+C ∧ 7*q≤8*p+C ∧ 10*q≤11*p+a+C ∧ 10*q≤10*p+2*a+C

private theorem size (s : State) (n : Nat) : reach s n≤n := by
  have hh := (Survey.gap s 0 n).2
  rw [Nat.zero_add,show reach s 0=0 from rfl,Nat.zero_add] at hh
  exact hh

theorem four : reach finiteBlank.toState 4=4 := by
  have hh := early Floe.bare.toState 4
  rw [Floe.samples.1] at hh
  have := size Floe.bare.toState 4
  change reach Floe.bare.toState 4=4
  omega

theorem cards (h : Spiral.Price p q a C) : Cards p q a C :=
  ⟨h _ (train_unique _) _,h _ (by decide) _,h _ (by decide) _,h _ (by decide) _,
    h _ Square.ten.1 _⟩

theorem necessary (h : Cards p q a C) : Faces p q a C := by
  obtain ⟨ht,h₄,h₈,h₁,h₂⟩ := h
  unfold Test at *
  rw [four,show finiteBlank.black.length=0 from rfl,Nat.mul_zero,
    Nat.mul_comm q 4,Nat.mul_comm p 4] at h₄
  rw [witnesses.1,show finiteBlank.black.length=0 from rfl,Nat.mul_zero,
    Nat.mul_comm q 7,Nat.mul_comm p 8] at h₈
  rw [witnesses.2,show notch.black.length=1 from rfl,Nat.mul_one,
    Nat.mul_comm q 10,Nat.mul_comm p 11] at h₁
  rw [Square.ten.2.2.1,Square.ten.2.1,Nat.mul_comm a 2,
    Nat.mul_comm q 10,Nat.mul_comm p 10] at h₂
  rw [(train_counts _).1,train_size,←Nat.mul_assoc q 6,←Nat.mul_assoc p 8,
    Nat.mul_comm q 6,Nat.mul_comm p 8] at ht
  refine ⟨?_,by omega,by omega,h₁,h₂⟩
  apply Nat.le_of_not_lt
  intro hn
  have hk := Nat.mul_le_mul_right (C+1) (show 8*p+a+1≤6*q from hn)
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at hk
  omega

private theorem slide {x y m n : Nat} (h : x≤y) (he : m≤n) :
    x*n+y*m≤y*n+x*m := by
  have hh := Nat.mul_le_mul_right (n-m) h
  rw [Nat.mul_sub,Nat.mul_sub] at hh
  have := Nat.mul_le_mul_left x he
  have := Nat.mul_le_mul_left y he
  omega

private theorem fresh {V B u : Nat} (ha : 5*u≤2*a)
    (hb : 4*u≤C) (he : 10*u≤2*a+C)
    (hv : 2*V≤5*B+10) (hz : B=0 → V≤4) :
    u*V≤a*B+C := by
  by_cases h₀ : B=0
  · have := Nat.mul_le_mul_left u (hz h₀)
    rw [Nat.mul_comm u 4] at this
    omega
  by_cases h₁ : B=1
  · have := Nat.mul_le_mul_left u (show V≤7 by omega)
    rw [Nat.mul_comm u 7] at this
    rw [h₁,Nat.mul_one]
    omega
  have hh := Nat.mul_le_mul_left u hv
  rw [Nat.mul_left_comm u 2 V,Nat.mul_add,Nat.mul_left_comm u 5 B,
    Nat.mul_comm u 10] at hh
  have hs := slide ha (show 2≤B by omega)
  rw [Nat.mul_assoc 5 u B,Nat.mul_assoc 2 a B,Nat.mul_comm (2*a) 2,
    Nat.mul_comm (5*u) 2] at hs
  omega

private theorem repeated {V B R u : Nat} (hp : 7*u≤4*p) (ha : 5*u≤2*a)
    (hb : 7*u≤p+C) (he : 10*u≤p+a+C)
    (hr : 1≤R) (hv : 4*V≤7*R+10*B+(if B=0 then 21 else 23)) :
    u*V≤p*R+a*B+C := by
  have ht := slide hp hr
  rw [Nat.mul_assoc 7 u R,Nat.mul_assoc 4 p R,Nat.mul_one,Nat.mul_one] at ht
  by_cases h₀ : B=0
  · have hh := Nat.mul_le_mul_left u (show 4*V≤7*R+21 by rw [ite_eq_left h₀] at hv;omega)
    rw [Nat.mul_left_comm u 4 V,Nat.mul_add,Nat.mul_left_comm u 7 R,
      Nat.mul_comm u 21] at hh
    omega
  have hs := slide ha (show 1≤B by omega)
  rw [Nat.mul_assoc 5 u B,Nat.mul_assoc 2 a B,Nat.mul_one,Nat.mul_one] at hs
  rw [ite_eq_right h₀] at hv
  have hh := Nat.mul_le_mul_left u hv
  rw [Nat.mul_left_comm u 4 V,Nat.mul_add,Nat.mul_add u (7*R),
    Nat.mul_left_comm u 7 R,Nat.mul_left_comm u 10 B,Nat.mul_comm u 23] at hh
  omega

theorem high (hp : 7*q≤11*p) (ha : 5*(q-p)≤2*a) (h : Faces p q a C) :
    Spiral.Price p q a C := by
  intro f _ N
  let V := reach f.toState N
  let B := f.black.length
  let u := q-p
  let R := N-V
  have hv : V≤N := size f.toState N
  obtain ⟨_,h₄,h₈,h₁,h₂⟩ := h
  have hu : u*V≤p*R+a*B+C := by
    by_cases hh : V=N
    · have hs := Square.marks f hh
      have hg := charge (s:=f.toState) (ps:=f.black) (fun _ h => of_decide_eq_true h) N
      have h₀ := Floe.three_quarters f.toState N
      change V≤white f.toState N+B at hg
      change 2*N≤5*B+10 at hs
      have hz := fresh (u:=u) (V:=V) (B:=B) (C:=C) ha
        (by unfold u;omega) (by unfold u;omega) (by omega) (by intro h;omega)
      omega
    have hh' := Glaze.endpoint f N
    change 11*V≤7*N+10*B+(if B=0 then 21 else 23) at hh'
    exact repeated (u:=u) (by unfold u;omega) ha (by unfold u;omega) (by unfold u;omega)
      (by unfold R;omega) (by unfold R;omega)
  have hq := Nat.mul_le_mul_right V (show q≤p+u by unfold u;omega)
  rw [Nat.add_mul] at hq
  have hn : p*N=p*V+p*R := by
    rw [←Nat.mul_add,show V+R=N by unfold R;omega]
  change q*V≤p*N+a*B+C
  omega

theorem price_iff (hp : 3*q≤5*p) (ha : 5*(q-p)≤2*a) :
    Spiral.Price p q a C ↔ Faces p q a C := by
  refine ⟨fun h => necessary (cards h),?_⟩
  intro h
  rcases Nat.le_total (11*p) (7*q) with hh|hh
  · exact (Glaze.affine hp hh a C).mpr ⟨h.1,h.2.2.1,h.2.2.2.1⟩
  · exact high hh ha h

theorem cards_iff (hp : 3*q≤5*p) (ha : 5*(q-p)≤2*a) :
    Cards p q a C ↔ Spiral.Price p q a C :=
  ⟨fun h => (price_iff hp ha).mpr (necessary h),cards⟩

#print axioms four
#print axioms cards
#print axioms necessary
#print axioms high
#print axioms price_iff
#print axioms cards_iff
end LangtonsAnt.Oblique.Clock.Snow.Five

/-!
# Least intercept, independent facets and exact scope

When the train slope is feasible, the ink threshold is also
necessary for the five tests to be complete for *every*
intercept. Just below it, the three- and four-mark experiments
both move ahead of the corresponding one- and two-mark ones.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Five
variable {p q a C : Nat}

def best (p q a : Nat) :=
  max (max (4*q-4*p) (7*q-8*p)) (max (10*q-11*p-a) (10*q-10*p-2*a))

theorem arithmetic :
    Faces p q a C ↔ 6*q≤8*p+a ∧ best p q a≤C := by
  unfold Faces best
  omega

theorem optimal (hp : 3*q≤5*p) (ha : 5*(q-p)≤2*a) :
    Spiral.Price p q a C ↔ 6*q≤8*p+a ∧ best p q a≤C :=
  (price_iff hp ha).trans arithmetic

theorem no_lower (ha : 2*a<5*(q-p)) :
    ¬Spiral.Price p q a (best p q a) := by
  intro h
  have ht := Glaze.obstruction (p:=p) (q:=q) (a:=a) (b:=best p q a) h
  have hs := Spiral.obstruction (B:=4) (r:=4) h (by decide)
  change q*15≤p*15+a*4+best p q a at hs
  rw [Nat.mul_comm q 15,Nat.mul_comm p 15,Nat.mul_comm a 4] at hs
  unfold best at ht hs
  omega

theorem scope (hp : 3*q≤5*p) :
    (∀ C, Spiral.Price p q a C ↔ Faces p q a C) ↔
    8*p+a<6*q ∨ 5*(q-p)≤2*a := by
  constructor
  · intro h
    by_cases ht : 6*q≤8*p+a
    · have he := (h (best p q a)).mpr (arithmetic.mpr ⟨ht,Nat.le_refl _⟩)
      exact .inr (Nat.le_of_not_lt (fun ha => no_lower ha he))
    · exact .inl (by omega)
  · rintro (ht|ha) C
    · exact ⟨fun h => necessary (cards h),fun h => (Nat.not_lt_of_ge h.1 ht).elim⟩
    · exact price_iff hp ha

/-- Domain bit first, then the five individual tests in order. -/
def mask (p q a C : Nat) :=
  [decide (3*q≤5*p ∧ 5*(q-p)≤2*a),
   decide (6*q≤8*p+a), decide (4*q≤4*p+C), decide (7*q≤8*p+C),
   decide (10*q≤11*p+a+C), decide (10*q≤10*p+2*a+C)]

theorem independent :
    mask 3 5 5 100=[true,false,true,true,true,true] ∧
    mask 4 5 4 3=[true,true,false,true,true,true] ∧
    mask 2 3 4 4=[true,true,true,false,true,true] ∧
    mask 4 6 5 10=[true,true,true,true,false,true] ∧
    mask 6 8 5 9=[true,true,true,true,true,false] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms arithmetic
#print axioms optimal
#print axioms no_lower
#print axioms scope
#print axioms independent
end LangtonsAnt.Oblique.Clock.Snow.Five
