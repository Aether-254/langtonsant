import SnowHookPlane

/-!
# Exact fixed-count prices through fifteen marks

Only the fourteen-mark case needs to replace the final vertex.
All other counts keep the earlier cost formula.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Helix
open Survey
open Tiny (Realized Best)
namespace Fourteen

def tariff (p q : Nat) : Nat :=
  max (q*88-p*115) (max (q*46-p*49) (max (q*42-p*43) (q*39-p*39)))

variable {p q n V : Nat}

theorem bound (hq : 0<q) (hl : 3*q≤5*p) (hr : Realized 14 n V) :
    q*V≤p*n+tariff p q := by
  unfold tariff
  by_cases h₀ : 3*p≤2*q
  · have hs := Helix.bound (by decide : 14≤15) hq hl hr
    change q*V≤p*n+max (q*88-p*115) (max (q*46-p*49) (q*40-p*40)) at hs
    omega
  by_cases h₁ : 4*p≤3*q
  · have := (bridge hq (by omega) h₁ hr).1
    omega
  by_cases h₂ : p≤q
  · have := (high hq (by omega) h₂ hr).1
    omega
  obtain ⟨f,_,_,rfl⟩ := hr
  have := Nat.mul_le_mul (show q≤p by omega) (Tiny.size f.toState n)
  omega

theorem price (hq : 0<q) (hl : 3*q≤5*p) (C : Nat) :
    (∀ f : FiniteState, f.black.Nodup → f.black.length=14 →
      ∀ i, q*reach f.toState i≤p*i+C) ↔ tariff p q≤C := by
  constructor
  · intro h
    have pay (i j : Nat) (hu : Realized 14 i j) : q*j≤p*i+C := by
      obtain ⟨f,hd,hb,rfl⟩ := hu
      exact h f hd hb i
    have h₀ := pay 115 88 (Center.sample 14)
    have h₁ := pay 49 46 (Rise.sample (by decide : 0<14) (by decide))
    have h₂ := pay 43 42 single
    have h₃ := pay 39 39 fresh
    unfold tariff
    omega
  · intro hc f hd hb i
    have := bound hq hl (n:=i) (V:=reach f.toState i) ⟨f,hd,hb,rfl⟩
    omega

theorem last_pairs (hq : 0<q) (hl : 3*q≤4*p) (hu : p<q) :
    Best 14 p q n V ↔ n=39 ∧ V=39 ∨ (3*q=4*p ∧ n=43 ∧ V=42) := by
  have hh := Nat.le_of_lt hu
  constructor
  · rintro ⟨h,he⟩
    have hg := he _ _ fresh
    obtain ⟨ha,hb⟩ := high hq hl hh h
    rcases hb.mp (by omega) with hw|hw|⟨hx,_⟩
    · exact .inl hw
    · exact .inr hw
    · omega
  · intro he
    have hr : Realized 14 n V := by
      rcases he with ⟨rfl,rfl⟩|⟨_,rfl,rfl⟩
      · exact fresh
      · exact single
    have hs := (high hq hl hh hr).2.mpr (by omega)
    refine ⟨hr,?_⟩
    intro i j hj
    have := (high hq hl hh hj).1
    omega

#print axioms bound
#print axioms price
#print axioms last_pairs
end Fourteen

def adjusted (B p q : Nat) := if B=14 then Fourteen.tariff p q else cost B p q

theorem price15 {B p q : Nat} (hb : B≤15) (hq : 0<q) (hl : 3*q≤5*p) (C : Nat) :
    (∀ f : FiniteState, f.black.Nodup → f.black.length=B →
      ∀ i, q*reach f.toState i≤p*i+C) ↔ adjusted B p q≤C := by
  unfold adjusted
  split
  next he =>
    subst B
    exact Fourteen.price hq hl C
  next he =>
    by_cases ht : B≤13
    · exact price_thirteen ht hq hl C
    exact price (by unfold Settled;omega) hq hl C

#print axioms price15
end LangtonsAnt.Oblique.Clock.Snow.Helix
