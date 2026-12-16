import SnowTinySplice
import SnowEnvelope

/-!
# The diagonal endpoint of the discovery tariff

Let z be the integer ceiling for an entirely fresh query prefix.
The spiral construction attains z at B=0,…,7 and B=9. No claim
that this is the only route to z is required.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Helix
open Survey
open Tiny (Realized Best)

def z (B : Nat) := if B=0 then 4 else (5*B+10)/2
def Full (B : Nat) := Realized B (z B) (z B)

variable {B p q n V : Nat}

theorem upper (h : Realized B n n) : n≤z B := by
  by_cases hb : B=0
  · subst B
    exact (Tiny.diagonal_iff (by decide : 0≤2)).mp h
  obtain ⟨f,_,rfl,hv⟩ := h
  have := Square.marks f hv
  unfold z
  rw [ite_eq_right hb]
  omega

theorem full (hb : Spiral.covered B) : Full B := by
  obtain ⟨f,hd,hf,_,_,hv,_⟩ := Spiral.exact_marks (Spiral.coverage.mpr hb)
  have he : 2*B+3+Spiral.offset B=z B := by
    unfold Spiral.offset z
    split <;> omega
  rw [he] at hv
  exact ⟨f,hd,hf,hv⟩

theorem diagonal (hf : Full B) : Realized B n n ↔ n≤z B := by
  refine ⟨upper,?_⟩
  intro hn
  obtain ⟨f,hd,hb,hv⟩ := hf
  have := (gap f.toState n (z B-n)).2
  rw [Nat.add_sub_of_le hn] at this
  have := Tiny.size f.toState n
  exact ⟨f,hd,hb,by omega⟩

theorem covered_iff (h : Spiral.covered B) : Realized B n n ↔ n≤z B :=
  diagonal (full h)

theorem vertex (hb : 0<B) (ht : B≤15) :
    Square.scale B*Rise.count B=Square.top B*Rise.time B+z B := by
  unfold Square.scale Square.top Square.Fine Rise.count Rise.time Rise.index z
  rw [ite_eq_right (show B≠0 by omega)]
  split <;> split <;> omega

theorem line (hb : 0<B) (ht : B≤15) (h : Realized B n V) :
    Square.scale B*V≤Square.top B*n+z B := by
  obtain ⟨f,hd,hf,rfl⟩ := h
  have := (Square.planes hb ht f hd hf n).2
  have := vertex hb ht
  omega

theorem high (hb : 0<B) (ht : B≤15) (hq : 0<q) (hh : p≤q)
    (hl : Square.top B*q≤Square.scale B*p) (h : Realized B n V) :
    q*V+p*z B≤p*n+q*z B ∧
    (q*V+p*z B=p*n+q*z B ↔
      (n=z B ∧ V=z B) ∨
      (Square.top B*q=Square.scale B*p ∧ Square.scale B*V=Square.top B*n+z B) ∨
      (p=q ∧ V=n)) := by
  have hs : 0<Square.scale B := by unfold Square.scale;split <;> decide
  have he : Square.scale B*z B=Square.top B*z B+z B := by
    unfold Square.scale Square.top
    split <;> omega
  have hv : V≤n := by
    obtain ⟨f,_,_,rfl⟩ := h
    exact Tiny.size _ _
  have hu := line hb ht h
  have hw : Square.scale B*V+Square.top B*z B≤Square.top B*n+Square.scale B*z B := by
    omega
  have hg := Square.sandwich hs (by decide : 0<1) hq hl
    (show 1*p≤1*q by omega) hw (show 1*V+1*z B≤1*n+1*z B by omega)
  simp only [Nat.one_mul] at hg
  rw [show V+z B=n+z B ↔ V=n by omega,
    show Square.scale B*V+Square.top B*z B=Square.top B*n+Square.scale B*z B ↔
      Square.scale B*V=Square.top B*n+z B by omega] at hg
  exact hg

/-- Even outside the counts already settled, this price is attained
exactly when a fully fresh endpoint exists. -/
theorem contact (hb : 0<B) (ht : B≤15) (hh : p<q)
    (hl : Square.top B*q<Square.scale B*p) :
    (Realized B n V ∧ q*V+p*z B=p*n+q*z B) ↔ Full B ∧ n=z B ∧ V=z B := by
  constructor
  · rintro ⟨h,he⟩
    rcases (high hb ht (by omega) (Nat.le_of_lt hh) (Nat.le_of_lt hl) h).2.mp he with
        ⟨rfl,rfl⟩|⟨hg,_⟩|⟨hg,_⟩
    · exact ⟨h,rfl,rfl⟩
    · omega
    · omega
  · rintro ⟨h,rfl,rfl⟩
    exact ⟨h,by omega⟩

#print axioms upper
#print axioms full
#print axioms diagonal
#print axioms covered_iff
#print axioms vertex
#print axioms line
#print axioms high
#print axioms contact
end LangtonsAnt.Oblique.Clock.Snow.Helix
