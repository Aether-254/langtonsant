import SnowLadderPrice
import SnowQuay

/-!
# A finite cap on all positive excesses in the strict region

We price H(B,R) only for R ≤ 2B. A full unit of margin at
both ends of the chord pays at least B. Absorb just half of
that payment into the square-root term, keeping the other
half to bound the size of every possible violation.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Ladder.Price.Dune
open Beacon

variable {B R H q a p C L : Nat}

def cut (q : Nat) := 900*(q*q)+100*q

theorem half (q : Nat) (hl : L≤30*Nat.sqrt B+50) :
    2*(q*L)≤B+cut q := by
  let x := Nat.sqrt B
  have hx : x*x≤B := Nat.sqrt_le _
  have ht := Winding.Fare.product (30*q) x
  rw [Nat.mul_assoc 30 q x,Nat.mul_assoc 30 q (30*q),
    Nat.mul_left_comm q 30 q] at ht
  have hh := Nat.mul_le_mul_left q (show L≤30*x+50 from hl)
  rw [Nat.mul_add,Nat.mul_left_comm q 30 x,Nat.mul_comm q 50] at hh
  unfold cut
  omega

theorem bounds (ha : 2*q<a) (hp : 8*q<a+2*p) (hr : R≤2*B) (hh : Last B R H) :
    2*(q*H)+B≤2*(a*B+p*R)+cut q := by
  obtain ⟨ht,_,_,hl⟩ := uniform hr hh
  have hm : scale B R≤Nat.sqrt B := Nat.min_le_right _ _
  have hx := half (L:=gap B R H) (B:=B) q (by omega)
  have hu := bill (W:=2*B-R) (show R+(2*B-R)=2*B by omega) ha hp
  have he := congrArg (fun z => q*z) ht
  change q*H=q*(2*B+3*R+gap B R H) at he
  rw [Nat.mul_add q (2*B+3*R)] at he
  omega

theorem violation (ha : 2*q<a) (hp : 8*q<a+2*p) (hr : R≤2*B) (hh : Last B R H)
    (h : a*B+p*R+C<q*H) :
    B+2*(C+1)≤cut q := by
  have := bounds ha hp hr hh
  omega

theorem finite (ha : 2*q<a) (hp : 8*q<a+2*p) :
    Pays q a p C ↔ ∀ B, B+2*(C+1)≤cut q → ∀ R, R≤2*B →
      q*Quay.maxTime B R≤a*B+p*R+C := by
  constructor
  · intro h B _ R hr
    exact h B R _ hr (Quay.inverse B R).1
  intro h B R H hr hh
  apply Nat.le_of_not_gt
  intro he
  have hv := h B (violation ha hp hr hh he) R hr
  rw [Quay.time_iff.mp hh] at hv
  omega

#print axioms half
#print axioms bounds
#print axioms violation
#print axioms finite
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Ladder.Price.Dune

/-!
# An executable least intercept with an attaining seed

Select an index of maximum truncated excess. Maximizing over R
then B retains an actual B,R pair, not just the largest value.
The functions are total; global optimality needs both strict
coefficient inequalities in the statements below.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Ladder.Price.Dune
open Beacon Survey

def peak (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if f (peak f k)<f (k+1) then k+1 else peak f k

theorem peak_spec (f : Nat → Nat) (k : Nat) :
    peak f k≤k ∧ ∀ i, i≤k → f i≤f (peak f k) := by
  induction k with
  | zero =>
    refine ⟨Nat.le_refl _,?_⟩
    intro i hi
    rw [show i=0 by omega] <;> exact Nat.le_refl _
  | succ k ih =>
    obtain ⟨hm,hg⟩ := ih
    rw [peak]
    split
    · refine ⟨Nat.le_refl _,?_⟩
      intro i hi
      by_cases hx : i≤k
      · have := hg i hx
        omega
      rw [show i=k+1 by omega]
      exact Nat.le_refl _
    refine ⟨by omega,?_⟩
    intro i hi
    by_cases hx : i≤k
    · exact hg i hx
    rw [show i=k+1 by omega]
    omega

def excess (q a p B R : Nat) := q*Quay.maxTime B R-(a*B+p*R)
def repeats (q a p B : Nat) := peak (excess q a p B) (2*B)
def row (q a p B : Nat) := excess q a p B (repeats q a p B)
def marks (q a p : Nat) := peak (row q a p) (cut q)
def least (q a p : Nat) := row q a p (marks q a p)

variable {q a p C B R : Nat}

theorem range (q a p : Nat) :
    marks q a p≤cut q ∧ repeats q a p (marks q a p)≤2*marks q a p :=
  ⟨(peak_spec (row q a p) (cut q)).1,
    (peak_spec (excess q a p (marks q a p)) (2*marks q a p)).1⟩

theorem greatest (hb : B≤cut q) (hr : R≤2*B) :
    excess q a p B R≤least q a p := by
  have hx : excess q a p B R≤row q a p B :=
    (peak_spec (excess q a p B) (2*B)).2 R hr
  exact Nat.le_trans hx ((peak_spec (row q a p) (cut q)).2 B hb)

theorem lower (h : Pays q a p C) : least q a p≤C := by
  let B := marks q a p
  let R := repeats q a p B
  have := h B R _ (range q a p).2 (Quay.inverse B R).1
  change q*Quay.maxTime B R-(a*B+p*R)≤C
  omega

theorem optimal (ha : 2*q<a) (hp : 8*q<a+2*p) :
    Pays q a p C ↔ least q a p≤C := by
  refine ⟨lower,?_⟩
  intro hc
  apply (finite ha hp).mpr
  intro B hb R hr
  have he := greatest (a:=a) (p:=p) (q:=q) (B:=B) (by omega) hr
  unfold excess at he
  omega

def champion (q a p : Nat) : FiniteState :=
  let B := marks q a p
  let R := repeats q a p B
  Quay.result B R (Beacon.upper B R)

theorem attainment (q a p : Nat) :
    let B := marks q a p
    let R := repeats q a p B
    let H := Quay.maxTime B R
    let f := champion q a p
    B≤cut q ∧ R≤2*B ∧ Last B R H ∧
      f.black.Nodup ∧ f.black.length=B ∧ reach f.toState H+R=H ∧
      Survey.fresh f.toState H=false ∧ least q a p=q*H-(a*B+p*R) := by
  let B := marks q a p
  let R := repeats q a p B
  obtain ⟨hb,hr⟩ := range q a p
  obtain ⟨hh,he,hf⟩ := Quay.inverse B R
  obtain ⟨hd,hm,_⟩ := Quay.witness B R (Beacon.upper B R)
  exact ⟨hb,hr,hh,hd,hm,he,hf,rfl⟩

theorem counterexample (h : C<least q a p) :
    let B := marks q a p
    let R := repeats q a p B
    let H := Quay.maxTime B R
    let f := champion q a p
    B≤cut q ∧ R≤2*B ∧ f.black.Nodup ∧ f.black.length=B ∧
      reach f.toState H+R=H ∧ a*B+p*R+C<q*H := by
  obtain ⟨hb,hr,_,hd,hm,he,_,hc⟩ := attainment q a p
  dsimp only
  exact ⟨hb,hr,hd,hm,he,by omega⟩

#print axioms peak_spec
#print axioms range
#print axioms greatest
#print axioms lower
#print axioms optimal
#print axioms attainment
#print axioms counterexample
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Ladder.Price.Dune
