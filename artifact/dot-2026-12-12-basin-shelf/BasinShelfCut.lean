import BasinConeReport

/-!
# Signed cone logic on a finite strip of queried sites

Only times strictly before N and columns X through X+11 are
inspected for the width bound. The head at time N must already
be at or east of column X+12. No bound on its later motion is
assumed, and approaching X+12 for the first time is not required.
-/
namespace LangtonsAnt.Basin.Cone.Shelf
open Grid Oct

def Narrow (s : State) (N : Nat) (X : Int) : Prop :=
  ∀ ⦃x y z⦄, X≤x → x<X+12 → Hit s N x y → Hit s N x z → z≤y+8

def Gap (s : State) (N : Nat) (X : Int) : Prop :=
  ∃ i j, i<j ∧ j<N ∧ X≤(run s i).pos.1 ∧ (run s i).pos.1<X+12 ∧
    (run s i).pos.1=(run s j).pos.1 ∧ 9≤((run s j).pos.2-(run s i).pos.2).natAbs

def Sample (s : State) (N : Nat) (q : Bool) (X y : Int) : Prop :=
  Hit s N X (sign q y)

structure EdgeAt (s : State) (N : Nat) (q : Bool) (X Y : Int) : Prop where
  side : s.pos.1<X
  blank : Clear s X
  form : (axisParity s-X-Y-1)%2=tag 8 q
  here : ∀ v, Hit s N X v → 0≤v-Y ∧ v-Y≤8
  west : ∀ v, Hit s N (X-1) v → gate 8 q (v-Y)

variable {s : State} {N t : Nat} {X Y y z : Int} {q : Bool}
  {p : Point} {d : Direction} {b : Board}

theorem narrow_of_no_gap (h : ¬Gap s N X) : Narrow s N X := by
  rintro x a c hx hu ⟨i,hi,hp⟩ ⟨j,hj,hr⟩
  apply Int.le_of_not_gt
  intro hh
  by_cases ht : i<j
  · exact h ⟨i,j,ht,hj,by rw [hp];exact hx,by rw [hp];exact hu,
      by rw [hp,hr],by rw [hp,hr];dsimp;omega⟩
  by_cases he : i=j
  · subst j
    rw [hp,Prod.mk.injEq] at hr
    omega
  exact h ⟨j,i,by omega,hi,by rw [hr];exact hx,by rw [hr];exact hu,
    by rw [hr,hp],by rw [hr,hp];dsimp;omega⟩

theorem Narrow.signed (h : Narrow s N X) (h₁ : Sample s N q X y)
    (h₂ : Sample s N q X z) : z≤y+8 := by
  cases q
  · exact h (Int.le_refl _) (by omega) h₁ h₂
  have : -y≤ -z+8 := h (Int.le_refl _) (by omega) h₂ h₁
  omega

theorem Narrow.low (h : Narrow s N X) (hy : Sample s N q X y) :
    ∃ b, Sample s N q X b ∧ b≤y ∧ ∀ c, Sample s N q X c → b≤c := by
  let P := fun n : Nat => ∃ b, Sample s N q X b ∧ n=(b+8-y).toNat
  obtain ⟨n,⟨b,hb,hn⟩,hm⟩ := exists_first_nat P ⟨_,y,hy,rfl⟩
  have := h.signed hb hy
  have aux (c) (hc : Sample s N q X c) : b≤c := by
    have := h.signed hc hy
    have h₁ : n≤(c+8-y).toNat := Nat.le_of_not_gt fun hg => hm _ hg ⟨c,hc,rfl⟩
    omega
  exact ⟨b,hb,aux _ hy,aux⟩

theorem before (he : X+12≤(run s N).pos.1) (h : Log s N X Y t p d b)
    (hp : p.1<12) : t<N := by
  have hh := congrArg Prod.fst h.here
  simp only [vec] at hh
  have := h.time
  by_cases ht : t=N
  · rw [ht] at hh
    omega
  omega

end LangtonsAnt.Basin.Cone.Shelf
