import ActiveWitness

/-!
# Matching a complete-word lower witness and a two-block upper bound

There is no supplied numerator. It is computed from the complete
active profile of the supplied period, including phase zero.
-/
namespace LangtonsAnt.Bilateral.Active.Certificate
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Window Visible Uniform Optimum Billing Receipt

variable {s : State} {v : Point} {w : List Bool}
  {i J k q z B M P Q : Nat}

structure Ticket where
  word : List Bool
  block : Nat
  depth : Nat

def score (k : Nat) (a : Ticket) := (Witness.phases k a.word).length

def accept (k : Nat) (a : Ticket) : Bool :=
  Lasso.verify [] a.word &&
    (Witness.flag k [] a.word 0 &&
      (decide (0<score k a) &&
        Trace.upper k (score k a) a.word.length a.block a.depth))

theorem check (a : Ticket) (k : Nat) :
    accept k a=true ↔ Witness.check k (score k a) a.word=true ∧ 0<score k a ∧
      Paired (Probe k a.depth) (score k a) a.word.length a.block := by
  rw [accept,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Lasso.verify_iff,decide_eq_true_eq,Trace.upper_iff,Witness.check_iff]
  exact ⟨fun h => ⟨⟨h.1,h.2.1,Nat.le_refl _⟩,h.2.2⟩,
    fun h => ⟨h.1.1,h.1.2.1,h.2⟩⟩

end LangtonsAnt.Bilateral.Active.Certificate

/-!
# Soundness, invalid inputs and a closed rate comparison

A successful ticket has positive period length, block length and
score. A periodic trace alone does not suffice for acceptance.
-/
namespace LangtonsAnt.Bilateral.Active.Certificate
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Window Visible Uniform Optimum Billing Receipt

variable {s : State} {v : Point} {w : List Bool}
  {i J k q z B M P Q : Nat}
variable {a c : Ticket}

theorem sound (ha : accept k a=true) :
    0<score k a ∧ Best k (score k a) a.word.length := by
  obtain ⟨hc,hq,hp⟩ := (check a k).mp ha
  exact ⟨hq,(Receipt.best_iff hq).mpr
    ⟨Witness.sound hc,a.block,a.depth,hp⟩⟩

theorem valid (ha : accept k a=true) :
    Lasso.Realizable [] a.word ∧ 0<a.word.length ∧ 0<a.block ∧
      0<score k a ∧ score k a≤a.word.length := by
  obtain ⟨hc,hq,hp⟩ := (check a k).mp ha
  have hr := (Witness.check_iff.mp hc).1
  exact ⟨hr,hr.1,hp.1,hq,(Witness.sound hc).fits⟩

theorem reject (hbad : (¬ Lasso.Realizable [] a.word) ∨ a.word.length=0 ∨
    a.block=0 ∨ score k a=0) : accept k a=false := by
  apply Bool.eq_false_iff.mpr
  intro ha
  obtain ⟨hr,hn,hb,hq,_⟩ := valid ha
  rcases hbad with hh|hh|hh|hh
  · exact hh hr
  · omega
  · omega
  · omega

theorem criterion (ha : accept k a=true) (z P : Nat) :
    Rate (All k) z P ↔ score k a*P≤z*a.word.length :=
  (sound ha).2.iff_rate z P

theorem agree (ha : accept k a=true) (hc : accept k c=true) :
    score k a*c.word.length=score k c*a.word.length :=
  (sound ha).2.equal (sound hc).2

end LangtonsAnt.Bilateral.Active.Certificate

/-!
# Reading back the complete set of qualifying lags

The universal bound is attained on a finite immediate translator.
The same exact set of lags qualifies on every other source of the
same complete tape, not just on the supplied seed.
-/
namespace LangtonsAnt.Bilateral.Active.Certificate
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Window Visible Uniform Optimum Billing Receipt

variable {s : State} {v : Point} {w : List Bool}
  {i J k q z B M P Q : Nat}
variable {a c : Ticket}

theorem membership (ha : accept k a=true) (hs : Lasso.Runs [] a.word s) (i : Nat) :
    i ∈ Witness.phases k a.word ↔ i<a.word.length ∧ low s k i := by
  rw [Witness.phases,Trace.mem,Nat.zero_add,
    Witness.flag_iff (valid ha).1 hs,and_iff_right (Nat.zero_le i)]

theorem finite (ha : accept k a=true) :
    ∃ s v, FiniteSupport s.board ∧ s.pos=(0,0) ∧ s.dir=.north ∧
      Lasso.Runs [] a.word s ∧ 0<a.word.length ∧ v≠(0,0) ∧
      HighwayFrom s 0 a.word.length v ∧ Cap s k ∧
      Sampled (low s k) 0 a.word.length (Witness.phases k a.word) := by
  have hs := Lasso.build (valid ha).1
  obtain ⟨v,hp,hv,hg,hc,he,_⟩ := Witness.input ((check a k).mp ha).1
  exact ⟨_,v,(Lasso.seed [] a.word).finiteSupport,hs.origin,hs.north,
    hs.tape,hp,hv,hg,hc,he⟩

end LangtonsAnt.Bilateral.Active.Certificate

/-!
# The numerator is forced at a positive optimum

The lower ticket could have requested a subset. Reapply the
universal rate to the full sample on the same word to see that
none of its qualifying phases can be omitted.
-/
namespace LangtonsAnt.Bilateral.Active.Certificate
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Window Visible Uniform Optimum Billing Receipt

variable {s : State} {v : Point} {w : List Bool}
  {i J k q z B M P Q : Nat}
variable {a c : Ticket}

theorem exact_score (hc : Witness.check k q w=true) (h : Best k q w.length) :
    (Witness.phases k w).length=q := by
  obtain ⟨hr,hf,hq⟩ := Witness.check_iff.mp hc
  have hh : Witness.check k (Witness.phases k w).length w=true :=
    Witness.check_iff.mpr ⟨hr,hf,Nat.le_refl _⟩
  have hu := (Witness.sound hh).price h.1
  exact Nat.le_antisymm (Nat.le_of_mul_le_mul_right hu h.denominator) hq

theorem complete (h : Best k q Q) (hq : 0<q) :
    ∃ a, accept k a=true ∧ score k a=q ∧ a.word.length=Q := by
  obtain ⟨hp,B,M,hb⟩ := (Receipt.best_iff hq).mp h
  obtain ⟨w,hw,hc⟩ := Witness.complete hp
  have hl := Trace.word_length hw
  let a : Ticket := ⟨w,B,M⟩
  have hs : score k a=q := exact_score hc (by rwa [hl])
  have hn : a.word.length=Q := hl
  refine ⟨a,(check a k).mpr ?_,hs,hn⟩
  rw [hs,hn]
  exact ⟨hc,hq,hb⟩

end LangtonsAnt.Bilateral.Active.Certificate

/-!
# The matching equivalence for specified integers

This concerns an attained numerator-denominator pair as stated,
not arbitrary representations of the same rational number.
-/
namespace LangtonsAnt.Bilateral.Active.Certificate
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Window Visible Uniform Optimum Billing Receipt

variable {s : State} {v : Point} {w : List Bool}
  {i J k q z B M P Q : Nat}
variable {a c : Ticket}

theorem matching :
    (∃ a, accept k a=true ∧ score k a=q ∧ a.word.length=Q) ↔
      0<q ∧ Best k q Q := by
  constructor
  · rintro ⟨a,ha,rfl,rfl⟩
    exact sound ha
  · exact fun h => complete h.2 h.1

def Positive (k : Nat) := ∃ q Q, 0<q ∧ Best k q Q

theorem exists_iff : (∃ a, accept k a=true) ↔ Positive k := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨_,_,sound ha⟩
  · rintro ⟨q,Q,hq,h⟩
    obtain ⟨a,ha,_,_⟩ := complete h hq
    exact ⟨a,ha⟩

end LangtonsAnt.Bilateral.Active.Certificate

/-!
# Where successful tickets exist

The translating threshold is existential. The canonical supplied
lower price establishes positivity unconditionally for caps ≥11.
-/
namespace LangtonsAnt.Bilateral.Active.Certificate
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Window Visible Uniform Optimum Billing Receipt

variable {s : State} {v : Point} {w : List Bool}
  {i J k q z B M P Q : Nat}
variable {a c : Ticket}

theorem positive_iff (h : Best k q Q) : Positive k ↔ 0<q := by
  constructor
  · rintro ⟨z,P,hz,hp⟩
    have hh := Nat.mul_pos hz h.denominator
    rw [hp.equal h] at hh
    exact Nat.pos_of_ne_zero (fun he => by rw [he,Nat.zero_mul] at hh;omega)
  · exact fun hq => ⟨q,Q,hq,h⟩

theorem threshold (hj : Threshold.Minimal J) : Positive k ↔ J≤k := by
  obtain ⟨q,Q,h⟩ := exists_best k
  exact (positive_iff h).trans (Threshold.positive_iff hj h)

theorem example_iff : Positive k ↔ Density.Example k := by
  obtain ⟨J,hj,_,_⟩ := Threshold.minimum
  exact (threshold hj).trans
    ⟨fun hl => hj.1.weaken hl,fun he => Nat.le_of_not_gt fun hl => hj.2 k hl he⟩

theorem above (hk : 11≤k) : Positive k := by
  obtain ⟨q,Q,h⟩ := exists_best k
  exact ⟨q,Q,Crown.positive h hk,h⟩

end LangtonsAnt.Bilateral.Active.Certificate
