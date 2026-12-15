import SnowRail
import SnowHail
import SnowStrip

/-!
# Exact time/ink tradeoff for coefficients from 3/5 to 5/8

The hypotheses on p and q are written without division and the
proof also handles p=q=0. V counts distinct sites queried in [0,n).
-/
namespace LangtonsAnt.Oblique.Clock.Snow
open Survey

def slope (p q : Nat) : Nat := 6*q-8*p
def price (p q B : Nat) : Nat :=
  slope p q*B + if B=0 then 7*q-8*p else 4*q-3*p

variable {p q B C m n V a b : Nat}

private theorem combine (α β d : Nat)
    (hl : 5*V≤3*n+6*B+11) (hu : 8*V≤5*n+8*B+d) :
    (5*α+8*β)*V≤(3*α+5*β)*n+(6*α+8*β)*B+(11*α+d*β) := by
  have h₁ := Nat.mul_le_mul_left α hl
  have h₂ := Nat.mul_le_mul_left β hu
  simp only [Nat.mul_add,Nat.mul_left_comm α 5,Nat.mul_left_comm α 3,
    Nat.mul_left_comm α 6,Nat.mul_comm α 11] at h₁
  simp only [Nat.mul_add,Nat.mul_left_comm β 8,Nat.mul_left_comm β 5,Nat.mul_comm β d] at h₂
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

theorem ceiling_at (hp : 3*q≤5*p) (hq : 8*p≤5*q)
    (f : FiniteState) (n : Nat) :
    q*reach f.toState n≤p*n+price p q f.black.length := by
  let α := 5*q-8*p
  let β := 5*p-3*q
  have el : 5*α+8*β=q := by omega
  have et : 3*α+5*β=p := by omega
  have eb : 6*α+8*β=slope p q := by unfold slope;omega
  have hw := Hail.finite (s:=f.toState) (ps:=f.black) (fun _ h => of_decide_eq_true h) n
  unfold price
  split
  next he =>
    have hh : 8*reach f.toState n≤5*n+8*f.black.length+16 := by
      have hu := bill (a:=9) (b:=16) (by decide) (by decide) (by decide) f n
      unfold Invoice at hu
      omega
    have h := combine α β 16 hw hh
    rw [el,et,eb,show 11*α+16*β=7*q-8*p by omega,Nat.add_assoc] at h
    exact h
  next =>
    have hu : 8*reach f.toState n≤5*n+8*f.black.length+17 :=
      bill (a:=8) (b:=17) (by decide) (by decide) (by decide) f n
    have h := combine α β 17 hw hu
    rw [el,et,eb,show 11*α+17*β=4*q-3*p by omega,Nat.add_assoc] at h
    exact h

theorem even_price (hq : 8*p≤5*q) :
    q*7=p*8+price p q 0 := by
  simp only [price,Nat.mul_zero,ite_true,Nat.zero_add]
  omega

theorem odd_price (hq : 8*p≤5*q) (hB : 0<B) :
    q*(6*B+4)=p*(8*B+3)+price p q B := by
  have es : 6*q=8*p+slope p q := by unfold slope;omega
  have el := congrArg (fun n => n*B) es
  change 6*q*B=(8*p+slope p q)*B at el
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc] at el
  rw [price,ite_eq_right (by omega),Nat.mul_add,Nat.mul_add,Nat.mul_left_comm q 6,
    Nat.mul_left_comm p 8]
  omega

/-- At every exact black count some state and some finite
    observation time attain both sides of the bound. -/
theorem attains (hq : 8*p≤5*q) (B : Nat) :
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧
      ∃ n, q*reach f.toState n=p*n+price p q B := by
  by_cases h : B=0
  · subst B
    obtain ⟨hd,hn,_,hv,_⟩ := Rail.even 0
    refine ⟨Rail.evenLine 0,hd,hn,8*0+8,?_⟩
    rw [hv]
    exact even_price hq
  · have hB : 0<B := by omega
    obtain ⟨hd,hn,_,hv,_⟩ := Rail.odd hB
    refine ⟨Rail.oddLine B,hd,hn,8*B+3,?_⟩
    rw [hv]
    exact odd_price hq hB

theorem fixed (hp : 3*q≤5*p) (hq : 8*p≤5*q) (B C : Nat) :
    (∀ f : FiniteState, f.black.Nodup → f.black.length=B →
      ∀ n, q*reach f.toState n≤p*n+C) ↔ price p q B≤C := by
  constructor
  · intro h
    obtain ⟨f,hd,hb,n,he⟩ := attains hq B
    have := h f hd hb n
    omega
  · intro h f _ hb n
    have := ceiling_at hp hq f n
    rw [hb] at this
    omega

#print axioms ceiling_at
#print axioms odd_price
#print axioms attains
#print axioms fixed
end LangtonsAnt.Oblique.Clock.Snow

/-!
# Every affine initial-ink price

The fixed-count envelope yields an exact criterion for charging
a units per initial mark plus a fixed intercept b, both natural.
-/
namespace LangtonsAnt.Oblique.Clock.Snow
open Survey

variable {p q a b : Nat}

theorem affine (hp : 3*q≤5*p) (hq : 8*p≤5*q) (a b : Nat) :
    (∀ f : FiniteState, f.black.Nodup → ∀ n,
      q*reach f.toState n≤p*n+a*f.black.length+b) ↔
    6*q≤8*p+a ∧ 7*q≤8*p+b ∧ 10*q≤11*p+a+b := by
  constructor
  · intro h
    have key (B : Nat) : price p q B≤a*B+b := by
      apply (fixed hp hq B _).mp
      intro f hd hb n
      rw [←hb,←Nat.add_assoc]
      exact h f hd n
    have h₀ := key 0
    have h₁ := key 1
    have h₂ := key (b+1)
    simp only [price,Nat.mul_zero,ite_true,Nat.zero_add] at h₀
    rw [price,ite_eq_right (by decide),Nat.mul_one,Nat.mul_one,slope] at h₁
    rw [price,ite_eq_right (by omega)] at h₂
    refine ⟨?_,by omega,by omega⟩
    apply Nat.le_of_not_lt
    intro hlt
    have hgap : a+1≤slope p q := by unfold slope;omega
    have hm := Nat.mul_le_mul_right (b+1) hgap
    rw [Nat.add_mul,Nat.one_mul] at hm
    omega
  · rintro ⟨hl,hm,hu⟩ f _ n
    have hv := ceiling_at hp hq f n
    unfold price at hv
    by_cases he : f.black.length=0
    · rw [he,Nat.mul_zero,ite_eq_left rfl] at hv
      rw [he,Nat.mul_zero]
      omega
    · have hgap : slope p q≤a := by unfold slope;omega
      have ht := Nat.mul_le_mul_right (f.black.length-1) hgap
      have hn : f.black.length=f.black.length-1+1 := by omega
      have hc : slope p q+(4*q-3*p)≤a+b := by unfold slope;omega
      rw [ite_eq_right he] at hv
      rw [hn,Nat.mul_succ] at hv
      rw [hn,Nat.mul_succ]
      omega

theorem hail_price (a b : Nat) :
    (∀ f : FiniteState, f.black.Nodup → ∀ n,
      5*reach f.toState n≤3*n+a*f.black.length+b) ↔ 6≤a ∧ 11≤b := by
  rw [affine (by decide) (by decide)]
  omega

theorem hail_maximum (B : Nat) :
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧
      ∃ n, 5*reach f.toState n=3*n+6*B+11 := by
  obtain ⟨f,hd,hb,n,he⟩ := attains (p:=3) (q:=5) (by decide) B
  refine ⟨f,hd,hb,n,?_⟩
  unfold price slope at he
  split at he <;> omega

#print axioms affine
#print axioms hail_price
#print axioms hail_maximum
end LangtonsAnt.Oblique.Clock.Snow
