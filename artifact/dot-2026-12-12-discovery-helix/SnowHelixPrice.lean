import SnowHelix

/-!
# A three-vertex formula for fixed-count discovery prices

The late point is the rail construction. The middle point is
the earliest maximizer on the 7/11 face. The third is all fresh.
For zero ink we use the earlier two-vertex blank result.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Helix
open Survey
open Tiny (Realized Best)

def cost (B p q : Nat) :=
  if B=0 then Tiny.cost B p q else
  max (q*Center.count B-p*Center.time B)
    (max (q*Rise.count B-p*Rise.time B) (q*z B-p*z B))

variable {B p q n V C : Nat}

private theorem extended (hb : 0<B) (ht : B≤15) (hq : 0<q) (hl : 3*q≤5*p)
    (hu : q*Center.count B≤p*Center.time B+C)
    (hv : q*Rise.count B≤p*Rise.time B+C)
    (hw : q*z B≤p*z B+C)
    (h : Realized B n V) : q*V≤p*n+C := by
  by_cases hp : 11*p≤7*q
  · obtain ⟨f,_,hf,rfl⟩ := h
    have hc := Glaze.ceiling_at hl hp f n
    rw [hf] at hc
    have := Center.tariff hp B
    omega
  by_cases hr : Square.scale B*p≤Square.top B*q
  · obtain ⟨f,hd,hf,rfl⟩ := h
    have hi : Square.Window B p q := ⟨hb,ht,hq,by omega,hr⟩
    have := (Square.blend hi f hd hf n).1
    omega
  by_cases hx : p≤q
  · have := (high hb ht hq hx (by omega) h).1
    omega
  obtain ⟨f,_,_,rfl⟩ := h
  have := Nat.mul_le_mul (show q≤p by omega) (Tiny.size f.toState n)
  omega

theorem bound (ht : B≤15) (hq : 0<q) (hl : 3*q≤5*p)
    (h : Realized B n V) : q*V≤p*n+cost B p q := by
  unfold cost
  split
  next h₀ =>
    obtain ⟨f,hd,hf,rfl⟩ := h
    exact (Tiny.cost_iff (by omega : B≤2) hq hl _).mpr (Nat.le_refl _) f hd hf n
  next h₀ =>
    exact extended (by omega) ht hq hl (by omega) (by omega) (by omega) h

theorem conditional (ht : B≤15) (hq : 0<q) (hl : 3*q≤5*p) (hi : Full B) (C : Nat) :
    (∀ f : FiniteState, f.black.Nodup → f.black.length=B →
      ∀ n, q*reach f.toState n≤p*n+C) ↔ cost B p q≤C := by
  constructor
  · intro h
    unfold cost
    split
    next h₀ => exact (Tiny.cost_iff (by omega : B≤2) hq hl C).mp h
    next h₀ =>
      obtain ⟨f,hf,hb,hv⟩ := Center.sample B
      obtain ⟨g,hg,hc,hw⟩ := Rise.sample (by omega : 0<B) (by omega)
      obtain ⟨a,ha,hd,hz⟩ := hi
      have h₁ := h f hf hb (Center.time B)
      have h₂ := h g hg hc (Rise.time B)
      have h₃ := h a ha hd (z B)
      rw [hv] at h₁
      rw [hw] at h₂
      rw [hz] at h₃
      omega
  · intro hc f hd hf n
    have := bound ht hq hl (n:=n) (V:=reach f.toState n) ⟨f,hd,hf,rfl⟩
    omega

theorem fixed (hb : Spiral.covered B) (hq : 0<q) (hl : 3*q≤5*p) (C : Nat) :
    (∀ f : FiniteState, f.black.Nodup → f.black.length=B →
      ∀ n, q*reach f.toState n≤p*n+C) ↔ cost B p q≤C := by
  have hi := full hb
  unfold Spiral.covered at hb
  exact conditional (by omega) hq hl hi C

/-- When the last vertex is available, it is the only winning pair
strictly after the upper breakpoint and before slope one. -/
theorem fresh_winner (hb : 0<B) (ht : B≤15) (hi : Full B) (hh : p<q)
    (hl : Square.top B*q<Square.scale B*p) :
    Best B p q n V ↔ n=z B ∧ V=z B := by
  have hs (i U : Nat) (h : Realized B i U) : q*U+p*z B≤p*i+q*z B :=
    (high hb ht (by omega) (Nat.le_of_lt hh) (Nat.le_of_lt hl) h).1
  constructor
  · rintro ⟨h,hg⟩
    have := hg _ _ hi
    have := hs _ _ h
    exact ((contact hb ht hh hl).mp ⟨h,by omega⟩).2
  · rintro ⟨rfl,rfl⟩
    exact ⟨hi,hs⟩

#print axioms bound
#print axioms conditional
#print axioms fixed
#print axioms fresh_winner
end LangtonsAnt.Oblique.Clock.Snow.Helix
