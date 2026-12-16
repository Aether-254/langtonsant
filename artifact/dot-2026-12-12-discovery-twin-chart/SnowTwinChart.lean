import SnowTwinFamily
import SnowHelixFace

/-!
# The extended all-fresh and fixed-price chart

The two-arm construction covers 8, 10, 11, 13 and 15 in addition
to the counts already supplied by the one-arm construction.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Helix
open Survey
open Tiny (Realized Best)

def Settled (B : Nat) := B≤15 ∧ B≠12 ∧ B≠14

variable {B p q n V D : Nat}

theorem extension (h : D*D≤8*B+2*D) (hz : 2*B+D=z B) : Full B := by
  obtain ⟨f,hd,hb,_,_,hv,_⟩ := Spiral.Twin.realized h
  rw [hz] at hv
  exact ⟨f,hd,hb,hv⟩

theorem complete (h : Settled B) : Full B := by
  by_cases hc : Spiral.covered B
  · exact full hc
  unfold Settled at h
  unfold Spiral.covered at hc
  have : B=8 ∨ B=10 ∨ B=11 ∨ B=13 ∨ B=15 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl
  · exact extension (D:=9) (by decide) rfl
  · exact extension (D:=10) (by decide) rfl
  · exact extension (D:=10) (by decide) rfl
  · exact extension (D:=11) (by decide) rfl
  · exact extension (D:=12) (by decide) rfl

theorem all_fresh (h : Settled B) : Realized B n n ↔ n≤z B :=
  diagonal (complete h)

theorem price (h : Settled B) (hq : 0<q) (hl : 3*q≤5*p) (C : Nat) :
    (∀ f : FiniteState, f.black.Nodup → f.black.length=B →
      ∀ i, q*reach f.toState i≤p*i+C) ↔ cost B p q≤C :=
  conditional h.1 hq hl (complete h) C

theorem steep (h : Settled B) (hb : 0<B) (hh : p<q)
    (hl : Square.top B*q<Square.scale B*p) :
    Best B p q n V ↔ n=z B ∧ V=z B :=
  fresh_winner hb h.1 (complete h) hh hl

theorem odd_face (h : Square.Fine B) (hq : 0<q) (hl : 4*p=3*q) :
    Best B p q n V ↔
    n=Rise.time B ∧ V=Rise.count B ∨ n=z B ∧ V=z B :=
  contact_odd h (complete (by unfold Square.Fine at h;unfold Settled;omega)) hq hl

/-- A measurement test at the lower of the two upper breakpoints.
The outer endpoints j=0 and j=Rise.time−Rise.count are realized
when Settled B; the test retains the actual realization hypothesis. -/
theorem broad_face (hb : 0<B) (ht : B≤15) (hf : ¬Square.Fine B)
    (hq : 0<q) (hl : 3*p=2*q) :
    Best B p q n V ↔ Realized B n V ∧
      ∃ j, Rise.count B+j≤Rise.time B ∧ n+3*j=Rise.time B ∧ V+2*j=Rise.count B := by
  have he : Square.scale B*p=Square.top B*q := by
    unfold Square.scale Square.top
    rw [ite_eq_right hf,ite_eq_right hf,hl]
  have hw : Square.Window B p q := ⟨hb,ht,hq,by omega,by omega⟩
  have hd : Rise.count B≤Rise.time B := by
    unfold Rise.count Rise.time Rise.index
    split <;> omega
  rw [middle hw,Square.Earlier,ite_eq_right hf]
  constructor
  · rintro ⟨hr,⟨hn,hv⟩|⟨he',_⟩|⟨_,j,_,hu,hn,hv⟩⟩
    · exact ⟨hr,0,by omega,by omega,by omega⟩
    · omega
    exact ⟨hr,j,hu,hn,hv⟩
  · rintro ⟨hr,j,hj,hn,hv⟩
    by_cases hz : j=0
    · exact ⟨hr,.inl ⟨by omega,by omega⟩⟩
    exact ⟨hr,.inr (.inr ⟨he,j,by omega,hj,hn,hv⟩)⟩

theorem unit (h : Settled B) (hq : 0<q) :
    Best B q q n V ↔ V=n ∧ n≤z B := by
  have h₀ : Realized B 0 0 := (all_fresh h).mpr (Nat.zero_le _)
  constructor
  · rintro ⟨hr,he⟩
    have hv : V≤n := by
      obtain ⟨f,_,_,rfl⟩ := hr
      exact Tiny.size _ _
    have hn : V=n := by
      have ha := he 0 0 h₀
      by_cases hc : V<n
      · have := Nat.mul_lt_mul_of_pos_left hc hq
        omega
      omega
    rw [hn] at hr
    exact ⟨hn,(all_fresh h).mp hr⟩
  · rintro ⟨rfl,hn⟩
    refine ⟨(all_fresh h).mpr hn,?_⟩
    rintro i _ ⟨f,_,_,rfl⟩
    exact Nat.add_le_add (Nat.mul_le_mul_left q (Tiny.size f.toState i)) (Nat.le_refl _)

theorem beyond (B : Nat) (h : q<p) : Best B p q n V ↔ n=0 ∧ V=0 := by
  obtain ⟨g,hg,hb,_⟩ := Center.sample B
  have h₀ : Realized B 0 0 := ⟨g,hg,hb,rfl⟩
  constructor
  · rintro ⟨⟨f,_,_,rfl⟩,he⟩
    have := Tiny.size f.toState n
    have hg := he 0 0 h₀
    by_cases hn : 0<n
    · have := Nat.mul_lt_mul_of_pos_right h hn
      have := Nat.mul_le_mul_left q (Tiny.size f.toState n)
      omega
    omega
  · rintro ⟨rfl,rfl⟩
    refine ⟨h₀,?_⟩
    rintro i _ ⟨f,_,_,rfl⟩
    have := Nat.mul_le_mul (Nat.le_of_lt h) (Tiny.size f.toState i)
    omega

#print axioms complete
#print axioms all_fresh
#print axioms price
#print axioms steep
#print axioms odd_face
#print axioms broad_face
#print axioms unit
#print axioms beyond
end LangtonsAnt.Oblique.Clock.Snow.Helix
