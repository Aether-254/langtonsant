import SnowLadderPrice
import SnowDiagram

/-!
# A single unresolved family on the outer face

The last horizon on R=2B cannot exceed 8B+5. Calling that
equality a spike does not assert that it ever occurs. We relate
it to the forward maximum at the same time, and isolate the two
unconditional contacts used by the price calculation.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Ladder.Price.Pylon
open Beacon Survey

def SpikeAt (B : Nat) : Prop := Last B (2*B) (8*B+5)
def Spike : Prop := ∃ B : Nat, SpikeAt B

variable {B R H W L q a p d C : Nat}

theorem zero : Last 0 0 4 := by
  obtain ⟨f,hd,hb,_,_,hv,_⟩ := Spiral.exact_marks (B:=0) (r:=1) (by omega)
  change reach f.toState 4=4 at hv
  refine ⟨⟨f,hd,hb,by omega⟩,?_⟩
  intro n hn
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨g,_,hg,ht⟩ := hn.earlier (show 5≤n from h)
  have := Floe.first_five g.toState
  have := charge (s:=g.toState) (ps:=g.black) (fun _ hx => of_decide_eq_true hx) 5
  omega

theorem one : Last 1 1 11 := by
  change Last 1 1 (Beacon.upper 1 1)
  exact pinned (by omega) (by unfold elbows budget spend;omega) (by omega)

theorem positive (h : SpikeAt B) : 0<B := by
  cases B with
  | zero =>
    have hh : 4=5 := zero.unique h
    omega
  | succ _ => omega

theorem end_volume (B : Nat) : SpikeAt B ↔ Surf.Wins B (8*B+5) (6*B+5) := by
  constructor
  · intro h
    unfold SpikeAt at h
    have hv := h.plateau.2.1
    rwa [show 8*B+5-2*B=6*B+5 by omega] at hv
  intro h
  obtain ⟨f,hd,hb,hv⟩ := h.1
  obtain ⟨H,hh⟩ := exists_last B (2*B)
  have hl := hh.2 (8*B+5) ⟨f,hd,hb,by omega⟩
  have hu := hh.1.bound
  unfold Beacon.upper at hu
  unfold SpikeAt
  rw [←show H=8*B+5 by omega]
  exact hh

theorem axis (he : 8*q+d=a+2*p) (B K : Nat) :
    q*(8*B+K)≤a*B+p*(2*B)+C ↔ q*K≤d*B+C := by
  have hh := congrArg (fun z => z*B) he
  change (8*q+d)*B=(a+2*p)*B at hh
  rw [Nat.add_mul,Nat.add_mul a,Nat.mul_assoc 8 q B,Nat.mul_assoc 2 p B] at hh
  rw [Nat.mul_add q,Nat.mul_left_comm q 8 B,Nat.mul_left_comm p 2 B]
  omega

theorem away (hw : 0<W) (hl : 4*L≤W+23) (hp : 4*p≤11*q) :
    q*L+p*W≤3*(q*W)+(3*q+p) := by
  have hh := Nat.mul_le_mul_left q hl
  rw [Nat.mul_left_comm q 4 L,Nat.mul_add,Nat.mul_comm q 23] at hh
  let k := W-1
  have hk : W=k+1 := by unfold k;omega
  have ht := Nat.mul_le_mul_right k hp
  rw [Nat.mul_assoc 4 p k,Nat.mul_assoc 11 q k] at ht
  rw [hk,Nat.mul_succ q] at hh
  rw [hk,Nat.mul_succ q,Nat.mul_succ p]
  omega

#print axioms zero
#print axioms one
#print axioms positive
#print axioms end_volume
#print axioms axis
#print axioms away
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Ladder.Price.Pylon

/-!
# Exact reduction to spikes

The test at d>0 leaves only the positive integers B with
dB<q, without any claim about which of them attain a spike.
At d=0 the surviving existence question ranges over all B.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Ladder.Price.Pylon
open Beacon

def Test (q d C : Nat) : Prop :=
  ∀ B : Nat, 1≤B → d*B<q → SpikeAt B → 5*q≤d*B+C

variable {q a p d C B H : Nat}

theorem contacts (he : 8*q+d=a+2*p) (h : Pays q a p C) :
    4*q≤C ∧ 3*q+p≤d+C ∧ Test q d C := by
  have h₀ := h 0 0 4 (by omega) zero
  have h₁ := h 1 1 11 (by omega) one
  refine ⟨by omega,by omega,?_⟩
  intro B _ _ hs
  have := (axis (C:=C) he B 5).mp (h B (2*B) _ (Nat.le_refl _) hs)
  omega

theorem full (he : 8*q+d=a+2*p) (hc : 4*q≤C) (ht : Test q d C)
    (hh : Last B (2*B) H) : q*H≤a*B+p*(2*B)+C := by
  by_cases hu : H=8*B+5
  · subst H
    apply (axis he B 5).mpr
    by_cases hx : d*B<q
    · have := ht B (positive hh) hx hh
      omega
    omega
  have hl := hh.1.bound
  unfold Beacon.upper at hl
  have hm := Nat.mul_le_mul_left q (show H≤8*B+4 by omega)
  exact Nat.le_trans hm ((axis he B 4).mpr (by omega))

theorem criterion (he : 8*q+d=a+2*p) (hp : 4*p≤11*q) :
    Pays q a p C ↔ 4*q≤C ∧ 3*q+p≤d+C ∧ Test q d C := by
  refine ⟨contacts he,?_⟩
  rintro ⟨hc,hc',hx⟩ B R H hr hh
  by_cases hv : R=2*B
  · subst R
    exact full he hc hx hh
  obtain ⟨ht,_,hl,_,_⟩ := geometry hr hh
  have hs := transfer (show R+(2*B-R)=2*B by omega) ht
    (show 8*q≤(8*q-2*p)+2*p by omega) (away (by omega) hl hp)
  have hw := congrArg (fun z => z*B) (show 8*q-2*p+d=a by omega)
  change (8*q-2*p+d)*B=a*B at hw
  rw [Nat.add_mul] at hw
  have hd := Nat.mul_le_mul_left d (show 1≤B by omega)
  rw [Nat.mul_one] at hd
  omega

theorem shortlist (hd : 0<d) :
    Test q d C ↔ ∀ B : Nat, 1≤B → B≤(q-1)/d → SpikeAt B → 5*q≤d*B+C := by
  constructor
  · intro ht B hb hm hs
    have hf := (Nat.le_div_iff_mul_le hd).mp hm
    rw [Nat.mul_comm B d] at hf
    have hg := Nat.mul_le_mul_right B hd
    rw [Nat.one_mul] at hg
    exact ht B hb (by omega) hs
  intro ht B hb hm hs
  apply ht B hb _ hs
  rw [Nat.le_div_iff_mul_le hd,Nat.mul_comm B d]
  omega

theorem simple (he : 8*q+d=a+2*p) (hp : 4*p≤11*q) (hg : q≤d ∨ 2*q≤p) :
    Pays q a p C ↔ max (4*q) (3*q+p-d)≤C := by
  rw [criterion he hp]
  constructor
  · intro h;omega
  intro h
  refine ⟨by omega,by omega,?_⟩
  intro B hb hm _
  have := Nat.mul_le_mul_left d hb
  rw [Nat.mul_one] at this
  omega

theorem boundary_iff (he : 8*q=a+2*p) (hp : 4*p≤11*q) :
    Pays q a p C ↔ 4*q≤C ∧ 3*q+p≤C ∧ (Spike → 5*q≤C) := by
  rw [criterion (d:=0) he hp]
  constructor
  · rintro ⟨hc,ht,hs⟩
    refine ⟨hc,by omega,?_⟩
    rintro ⟨B,hb⟩
    by_cases hq : q=0
    · omega
    have := hs B (positive hb) (by omega) hb
    omega
  rintro ⟨hc,ht,hs⟩
  refine ⟨hc,by omega,?_⟩
  intro B _ _ hb
  have := hs ⟨B,hb⟩
  omega

theorem dichotomy (he : 8*q=a+2*p) (hp : p<2*q) :
    (Spike → (Pays q a p C ↔ 5*q≤C)) ∧
    (¬Spike → (Pays q a p C ↔ max (4*q) (3*q+p)≤C)) := by
  rw [boundary_iff he (by omega)]
  constructor
  · intro h
    constructor
    · exact fun t => t.2.2 h
    exact fun ht => ⟨by omega,by omega,fun _ => ht⟩
  intro h
  constructor
  · intro ht;omega
  intro ht
  exact ⟨by omega,by omega,fun hs => (h hs).elim⟩

#print axioms contacts
#print axioms full
#print axioms criterion
#print axioms shortlist
#print axioms simple
#print axioms boundary_iff
#print axioms dichotomy
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Ladder.Price.Pylon
