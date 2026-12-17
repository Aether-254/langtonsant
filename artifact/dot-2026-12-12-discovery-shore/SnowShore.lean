import SnowSkyline
import SnowPylon

/-!
# Pricing the longest experiment with no upper cap on R

For an actual prefix with V distinct queries, exactly R=N−V
queries are repeats. Conversely any witness at the longest
permitted horizon has exactly the allowed number of repeats.
These two facts convert between inverse and forward prices,
preserving the intercept without any additional search.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Ladder.Price.Shore
open Survey Beacon Winding

def Whole (q a p C : Nat) : Prop :=
  ∀ B R H, Last B R H → q*H≤a*B+p*R+C

variable {B R V N q a p C D : Nat}

theorem necessary (h : Whole q a p C) : q≤p := by
  apply Nat.le_of_not_gt
  intro hp
  let r := C+1
  obtain ⟨H,hh⟩ := exists_last 0 r
  have h₁ := h 0 r H hh
  have h₂ := Nat.mul_le_mul_left q hh.plateau.1
  have h₃ := Nat.mul_le_mul_right r (show p+1≤q from hp)
  rw [Nat.succ_mul] at h₃
  have hr : r=C+1 := rfl
  omega

theorem exchange (hq : q≤p) (hr : V+R=N) :
    q*N≤a*B+p*R+C ↔ p*V≤(p-q)*N+a*B+C := by
  have h₁ := congrArg (fun z => z*N) (Nat.sub_add_cancel hq)
  change (p-q+q)*N=p*N at h₁
  rw [Nat.add_mul] at h₁
  have h₂ := congrArg (fun z => p*z) hr
  change p*(V+R)=p*N at h₂
  rw [Nat.mul_add] at h₂
  omega

theorem bridge (hq : q≤p) :
    Whole q a p C ↔ Spiral.Price (p-q) p a C := by
  constructor
  · intro h f hd n
    let B := f.black.length
    let V := reach f.toState n
    let R := n-V
    have hs : V≤n := Winding.size f.toState n
    have hr : V+R=n := by unfold R;omega
    obtain ⟨H,hh⟩ := exists_last B R
    have hl : n≤H := hh.2 n ⟨f,hd,rfl,Nat.le_of_eq hr.symm⟩
    exact (exchange hq hr (a:=a) (B:=B) (C:=C)).mp
      (Nat.le_trans (Nat.mul_le_mul_left q hl) (h B R H hh))
  intro h B R H hh
  obtain ⟨f,hd,hb,hf⟩ := hh.1
  have hr := (hh.forced f hd hb hf).1
  apply (exchange hq hr).mpr
  have ht := h f hd H
  rwa [hb] at ht

theorem whole_iff :
    Whole q a p C ↔ q≤p ∧ Spiral.Price (p-q) p a C :=
  ⟨fun h => ⟨necessary h,(bridge (necessary h)).mp h⟩,fun h => (bridge h.1).mpr h.2⟩

theorem exists_iff (hp : 5*q≤2*p) :
    (∃ C, Whole q a p C) ↔ Allowed q a p := by
  have he : (∃ C, Whole q a p C) ↔ ∃ C, Spiral.Price (p-q) p a C :=
    exists_congr (fun _ => bridge (by omega : q≤p))
  rw [he,Weave.exists_iff (by omega : 3*p≤5*(p-q))]
  unfold Weave.Admits Allowed
  omega

theorem unrestricted_iff_restricted (hp : 5*q≤2*p) :
    (∃ C, Whole q a p C) ↔ ∃ C, Pays q a p C :=
  (exists_iff hp).trans (Price.criterion q a p).symm

theorem accept_iff (hp : 5*q≤2*p) :
    Skyline.accept (p-q) p a C=true ↔ Whole q a p C := by
  rw [bridge (by omega : q≤p),Skyline.accept_iff (by omega : 3*p≤5*(p-q))]

theorem absent (hp : 5*q≤2*p) :
    Skyline.least (p-q) p a=none ↔ ¬∃ C, Whole q a p C := by
  have he : (∃ C, Whole q a p C) ↔ ∃ C, Spiral.Price (p-q) p a C :=
    exists_congr (fun _ => bridge (by omega : q≤p))
  rw [he,Skyline.absent (by omega : 3*p≤5*(p-q))]

theorem threshold (hp : 5*q≤2*p) (h : Skyline.least (p-q) p a=some D) :
    Whole q a p C ↔ D≤C :=
  (bridge (by omega : q≤p)).trans (Skyline.threshold (by omega : 3*p≤5*(p-q)) h)

theorem optimal (hp : 5*q≤2*p) :
    Skyline.least (p-q) p a=some C ↔ Whole q a p C ∧ ∀ D, Whole q a p D → C≤D := by
  simp only [bridge (by omega : q≤p)]
  exact Skyline.optimal (by omega : 3*p≤5*(p-q))

#print axioms necessary
#print axioms exchange
#print axioms bridge
#print axioms whole_iff
#print axioms exists_iff
#print axioms unrestricted_iff_restricted
#print axioms accept_iff
#print axioms absent
#print axioms threshold
#print axioms optimal
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Ladder.Price.Shore

/-!
# Closed-form intercepts on the common outer region

The first expression comes directly from the three arithmetic
tests in Skyline.accept, the second from the spike-free branch
of Pylon.simple. Every subtraction below is natural subtraction.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Ladder.Price.Shore
open Winding

variable {q a p C : Nat}

def broad (q a p : Nat) := max (8*q-p) (11*q-p-a)
def narrow (q a p : Nat) := max (4*q) (11*q-p-a)

theorem global_formula (hp : 5*q≤2*p) (hs : 4*p≤11*q) (ha : 8*q≤a+2*p) :
    Whole q a p C ↔ broad q a p≤C := by
  rw [←accept_iff hp]
  unfold Skyline.accept broad
  split
  · exact ⟨fun _ => by omega,fun _ => rfl⟩
  rw [ite_eq_left (by omega : 11*(p-q)≤7*p),decide_eq_true_eq]
  omega

theorem restricted_formula (hp : 5*q≤2*p) (hs : 4*p≤11*q) (ha : 8*q≤a+2*p) :
    Pays q a p C ↔ narrow q a p≤C := by
  rw [Pylon.simple (by omega : 8*q+(a+2*p-8*q)=a+2*p) hs (.inr (by omega))]
  unfold narrow
  omega

#print axioms global_formula
#print axioms restricted_formula
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Ladder.Price.Shore
