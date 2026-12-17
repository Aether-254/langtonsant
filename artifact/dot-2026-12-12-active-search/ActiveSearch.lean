import ActiveCertificate

/-!
# Finite stages need only the word and two cutoffs

A stage tests precisely the tickets with bounded maximum coordinate.
Its contents are independent of the cap k.
-/
namespace LangtonsAnt.Bilateral.Active.Search
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Uniform Optimum Certificate

variable {a c : Ticket} {w : List Bool} {k n i j J q Q : Nat}

def height (a : Ticket) := max a.word.length (max a.block a.depth)

def words (n : Nat) := (List.range (n+1)).flatMap Focus.book

def catalog (n : Nat) :=
  let ns := List.range (n+1)
  (words n).flatMap fun w =>
    ns.flatMap fun b => ns.map fun d => Ticket.mk w b d

theorem spelling : w ∈ words n ↔ w.length≤n := by
  rw [words,List.mem_flatMap]
  constructor
  · rintro ⟨i,hi,hw⟩
    rw [Trace.word_length hw]
    exact Nat.le_of_lt_succ (List.mem_range.mp hi)
  · intro h
    exact ⟨w.length,List.mem_range.mpr (Nat.lt_succ_of_le h),Focus.entry w⟩

theorem member : a ∈ catalog n ↔ height a≤n := by
  simp only [catalog,List.mem_flatMap,spelling,List.mem_range,List.mem_map]
  constructor
  · rintro ⟨w,hw,b,hb,d,hd,rfl⟩
    change max w.length (max b d)≤n
    omega
  · intro h
    unfold height at h
    exact ⟨a.word,by omega,a.block,by omega,a.depth,by omega,rfl⟩

end LangtonsAnt.Bilateral.Active.Search

/-!
# A bounded first-success search

Failure at one stage means exactly absence of an accepted ticket
in its finite box. It is not a proof of zero rate.
-/
namespace LangtonsAnt.Bilateral.Active.Search
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Uniform Optimum Certificate

variable {a c : Ticket} {w : List Bool} {k n i j J q Q : Nat}

def stage (k n : Nat) := (catalog n).find? (accept k)

theorem returned (hs : stage k n=some a) : height a≤n ∧ accept k a=true :=
  ⟨member.mp (List.mem_of_find?_eq_some hs),List.find?_some hs⟩

theorem misses :
    stage k n=none ↔ ∀ a, height a≤n → ¬ accept k a=true := by
  simp only [stage,List.find?_eq_none,member]

theorem found :
    (∃ a, stage k n=some a) ↔ ∃ a, height a≤n ∧ accept k a=true := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,returned ha⟩
  · rintro ⟨a,hl,ha⟩
    cases hs : stage k n with
    | none => exact False.elim (misses.mp hs a hl ha)
    | some u => exact ⟨u,rfl⟩

theorem later (hs : stage k i=some a) (hl : i≤j) :
    ∃ c, stage k j=some c ∧ score k a*c.word.length=score k c*a.word.length := by
  obtain ⟨h₀,h₁⟩ := returned hs
  obtain ⟨c,hc⟩ := found.mpr ⟨a,Nat.le_trans h₀ hl,h₁⟩
  exact ⟨c,hc,Certificate.agree h₁ (returned hc).2⟩

end LangtonsAnt.Bilateral.Active.Search

/-!
# Success at a finite stage is equivalent to a positive optimum

The existential stage bound is used to prove termination, not
as extra input to the executable search.
-/
namespace LangtonsAnt.Bilateral.Active.Search
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Uniform Optimum Certificate

variable {a c : Ticket} {w : List Bool} {k n i j J q Q : Nat}

theorem eventual (h : Positive k) :
    ∃ N, ∀ n, N≤n → ∃ a, stage k n=some a := by
  obtain ⟨a,ha⟩ := Certificate.exists_iff.mpr h
  exact ⟨height a,fun _ hn => found.mpr ⟨a,hn,ha⟩⟩

theorem some_iff : (∃ n a, stage k n=some a) ↔ Positive k := by
  constructor
  · rintro ⟨n,a,ha⟩
    exact Certificate.exists_iff.mp ⟨a,(returned ha).2⟩
  · intro h
    obtain ⟨N,hN⟩ := eventual h
    exact ⟨N,hN N (Nat.le_refl _)⟩

theorem all_iff :
    (∃ N, ∀ n, N≤n → ∃ a, stage k n=some a) ↔ Positive k := by
  refine ⟨?_,eventual⟩
  rintro ⟨N,hN⟩
  exact some_iff.mp ⟨N,hN N (Nat.le_refl _)⟩

theorem never_iff : (∀ n, stage k n=none) ↔ ¬Positive k := by
  constructor
  · intro hn h
    obtain ⟨n,a,ha⟩ := some_iff.mpr h
    rw [hn n] at ha
    contradiction
  · intro hn n
    exact misses.mpr fun a _ ha => hn (Certificate.exists_iff.mp ⟨a,ha⟩)

end LangtonsAnt.Bilateral.Active.Search

/-!
# Numerator zero, minimal translating cap and unbounded positive domain
-/
namespace LangtonsAnt.Bilateral.Active.Search
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Uniform Optimum Certificate

variable {a c : Ticket} {w : List Bool} {k n i j J q Q : Nat}

theorem zero_iff (h : Best k q Q) :
    (∀ n, stage k n=none) ↔ q=0 := by
  rw [never_iff,Certificate.positive_iff h]
  omega

theorem threshold (hj : Threshold.Minimal J) :
    (∃ n a, stage k n=some a) ↔ J≤k :=
  some_iff.trans (Certificate.threshold hj)

theorem covered (hk : 11≤k) : ∃ n a, stage k n=some a :=
  some_iff.mpr (Certificate.above hk)

theorem shrinking (h : Positive k) (hn : stage k n=none) :
    (eventual h).choose-(n+1)<(eventual h).choose-n := by
  have hl : n<(eventual h).choose := by
    apply Nat.lt_of_not_ge
    intro hh
    obtain ⟨a,ha⟩ := (eventual h).choose_spec n hh
    rw [hn] at ha
    contradiction
  omega

end LangtonsAnt.Bilateral.Active.Search

/-!
# A proof-guarded total procedure

Both the accepted ticket and the stage index are retained. The
non-effective bound occurs only in the termination proof.
-/
namespace LangtonsAnt.Bilateral.Active.Search
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Uniform Optimum Certificate

variable {a c : Ticket} {w : List Bool} {k n i j J q Q : Nat}

structure Result (k n : Nat) where
  index : Nat
  ticket : Ticket
  lower : n≤index
  seen : stage k index=some ticket
  earlier : ∀ j, n≤j → j<index → stage k j=none

def back (hn : stage k n=none) (r : Result k (n+1)) : Result k n :=
  ⟨r.index,r.ticket,Nat.le_trans (Nat.le_succ _) r.lower,r.seen,by
    intro j hj hl
    by_cases hi : j=n
    · rwa [hi]
    exact r.earlier j (by omega) hl⟩

def seek (k : Nat) (h : Positive k) (n : Nat) : Result k n :=
  match hs : stage k n with
  | some a => ⟨n,a,Nat.le_refl _,hs,by intro j hj hl;omega⟩
  | none => back hs (seek k h (n+1))
termination_by (eventual h).choose-n
decreasing_by exact shrinking h hs

def solve (k : Nat) (h : Positive k) := seek k h 0

def eleven (k : Nat) (hk : 11≤k) := solve k (Certificate.above hk)

end LangtonsAnt.Bilateral.Active.Search

/-!
# The first successful stage minimizes the maximum coordinate

No claim about minimum period, number of marks, or individual
minimal cutoffs is implied by this objective.
-/
namespace LangtonsAnt.Bilateral.Active.Search
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Uniform Optimum Certificate

variable {a c : Ticket} {w : List Bool} {k n i j J q Q : Nat}

theorem Result.accepted (r : Result k n) : accept k r.ticket=true :=
  (returned r.seen).2

theorem Result.least (r : Result k 0) (ha : accept k a=true) : r.index≤height a := by
  apply Nat.le_of_not_gt
  intro hn
  exact misses.mp (r.earlier _ (Nat.zero_le _) hn) a (Nat.le_refl _) ha

theorem Result.exact (r : Result k 0) : height r.ticket=r.index :=
  Nat.le_antisymm (returned r.seen).1 (r.least r.accepted)

theorem Result.bounded (r : Result k 0) :
    ∀ a, accept k a=true → height r.ticket≤height a :=
  fun _ ha => by rw [r.exact];exact r.least ha

end LangtonsAnt.Bilateral.Active.Search

/-!
# What the result certifies

The rate is an attained ratio, represented by its actual score and
positive word length. It need not be reduced.
-/
namespace LangtonsAnt.Bilateral.Active.Search
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Uniform Optimum Certificate

variable {a c : Ticket} {w : List Bool} {k n i j J q Q : Nat}

theorem answer (h : Positive k) :
    let r := solve k h
    height r.ticket=r.index ∧ accept k r.ticket=true ∧
    (∀ a, accept k a=true → r.index≤height a) ∧
    0<score k r.ticket ∧ Best k (score k r.ticket) r.ticket.word.length := by
  let r := solve k h
  exact ⟨r.exact,r.accepted,fun _ ha => r.least ha,Certificate.sound r.accepted⟩

theorem price (hk : 11≤k) (z P : Nat) :
    let a := (eleven k hk).ticket
    Rate (All k) z P ↔ score k a*P≤z*a.word.length :=
  Certificate.criterion (eleven k hk).accepted z P

end LangtonsAnt.Bilateral.Active.Search
