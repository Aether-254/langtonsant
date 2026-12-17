import ActiveTrace
import LassoSeed

/-!
# Future use in an ultimately periodic source

Use absolute query times N≥i in the original pose frame. A cell
visited only before i is no longer active. A hit at i itself counts.
-/
namespace LangtonsAnt.Bilateral.Active.Witness
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Window Visible Uniform Optimum

variable {s r : State} {p v : Point} {u w : List Bool} {f : FiniteState}
  {i k q z Q P : Nat} {es : List Nat}

def future (u w : List Bool) (i : Nat) (p : Point) :=
  (Lasso.visits u w p).any (fun n => decide (i≤n))

theorem future_iff (h : Lasso.Source u w s) :
    future u w i p=true ↔ Scanned (run s i) p := by
  rw [future,List.any_eq_true]
  constructor
  · rintro ⟨n,hn,ht⟩
    have hl := of_decide_eq_true ht
    refine ⟨n-i,?_⟩
    rw [← run_add,Nat.add_sub_of_le hl]
    exact h.visits.mp hn
  · rintro ⟨j,hj⟩
    refine ⟨i+j,h.visits.mpr ?_,decide_eq_true_iff.mpr (Nat.le_add_right _ _)⟩
    rwa [run_add]

theorem black (f : FiniteState) (p : Point) (i : Nat) :
    p ∈ (f.run i).black ↔ (run f.toState i).board p=true := by
  rw [← FiniteState.toState_run]
  exact decide_eq_true_iff.symm

end LangtonsAnt.Bilateral.Active.Witness

/-!
# Compute the complete active list at each snapshot

This uses one lasso seed in its initial coordinates, not a new
seed or an independently rotated word for each phase.
-/
namespace LangtonsAnt.Bilateral.Active.Witness
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Window Visible Uniform Optimum

variable {s r : State} {p v : Point} {u w : List Bool} {f : FiniteState}
  {i k q z Q P : Nat} {es : List Nat}

def marks (u w : List Bool) (i : Nat) :=
  distinct (((Lasso.seed u w).run i).black.filter (future u w i))

def flag (k : Nat) (u w : List Bool) (i : Nat) :=
  decide ((marks u w i).length≤k)

theorem stock (h : Lasso.Realizable u w) (i : Nat) :
    Stock (run (Lasso.seed u w).toState i) (marks u w i) := by
  refine ⟨distinct_clean _,?_⟩
  intro p
  rw [marks,mem_distinct,List.mem_filter,black,future_iff (Lasso.build h),Used,and_comm]

theorem cost (h : Lasso.Realizable u w) (k i : Nat) :
    (marks u w i).length≤k ↔ low (Lasso.seed u w).toState k i := by
  have hs := stock h i
  exact ⟨fun hl => ⟨_,hl,fun p => (hs.mem p).mpr⟩,
    fun hc => Compact.extent hc hs.clean (fun p => (hs.mem p).mp)⟩

end LangtonsAnt.Bilateral.Active.Witness

/-!
# Any other source of the same complete read tape

A realizable lasso has a finite representative. No such support
restriction is imposed on the source compared against that tape.
-/
namespace LangtonsAnt.Bilateral.Active.Witness
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Window Visible Uniform Optimum

variable {s r : State} {p v : Point} {u w : List Bool} {f : FiniteState}
  {i k q z Q P : Nat} {es : List Nat}

theorem flag_iff (h : Lasso.Realizable u w) (hs : Lasso.Runs u w s) (k i : Nat) :
    flag k u w i=true ↔ low s k i := by
  have he : readColor (run (Lasso.seed u w).toState i)=readColor (run s i) := by
    funext j
    rw [read_after,read_after,(Lasso.build h).tape,hs]
  rw [flag,decide_eq_true_eq,cost h]
  exact ⟨cap_tape he,cap_tape he.symm⟩

theorem profile (h : Lasso.Realizable u w) (hs : Lasso.Runs u w s) (k i : Nat) :
    (marks u w i).length≤k ↔ Cap (run s i) k := by
  have he := flag_iff h hs k i
  rwa [flag,decide_eq_true_eq] at he

end LangtonsAnt.Bilateral.Active.Witness

/-!
# Testing a period word at phase zero

Require the starting cap as well as q positions at that cap in
one whole period. The seed and the active counts are derived data.
-/
namespace LangtonsAnt.Bilateral.Active.Witness
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Window Visible Uniform Optimum

variable {s r : State} {p v : Point} {u w : List Bool} {f : FiniteState}
  {i k q z Q P : Nat} {es : List Nat}

def phases (k : Nat) (w : List Bool) :=
  Trace.hits (flag k [] w) 0 w.length

def check (k q : Nat) (w : List Bool) :=
  Lasso.verify [] w && (flag k [] w 0 && decide (q≤(phases k w).length))

theorem check_iff :
    check k q w=true ↔ Lasso.Realizable [] w ∧ flag k [] w 0=true ∧
      q≤(phases k w).length := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Lasso.verify_iff,decide_eq_true_eq]

theorem nonempty (h : check k q w=true) : 0<w.length :=
  (check_iff.mp h).1.1

theorem input (h : check k q w=true) :
    ∃ v, 0<w.length ∧ v≠(0,0) ∧ HighwayFrom (Lasso.seed [] w).toState 0 w.length v ∧
      Cap (Lasso.seed [] w).toState k ∧
      Sampled (low (Lasso.seed [] w).toState k) 0 w.length (phases k w) ∧
      q≤(phases k w).length := by
  obtain ⟨hr,hf,hq⟩ := check_iff.mp h
  have hs := Lasso.build hr
  have he := flag_iff hr hs.tape k
  exact ⟨_,hr.1,hs.nonzero,hs.highway,(he 0).mp hf,Trace.full he 0 w.length,hq⟩

end LangtonsAnt.Bilateral.Active.Witness

/-!
# An accepted word yields a lower pair

Normalize only after exhibiting the actual period and sampled
positions. If more than q qualify, take any q of them.
-/
namespace LangtonsAnt.Bilateral.Active.Witness
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Window Visible Uniform Optimum

variable {s r : State} {p v : Point} {u w : List Bool} {f : FiniteState}
  {i k q z Q P : Nat} {es : List Nat}

theorem sound (h : check k q w=true) : Pair k q w.length := by
  obtain ⟨hr,hf,hq⟩ := check_iff.mp h
  have hs := Lasso.build hr
  have hi := flag_iff hr hs.tape k
  have hc : Cap (Lasso.seed [] w).toState k := (hi 0).mp hf
  obtain ⟨es,hh,hl⟩ := Trace.choose (b:=0) (n:=w.length) hi hq
  obtain ⟨r,hg,he⟩ := Average.normalize hc
  obtain ⟨v,hv⟩ := Average.period hs.highway he
  exact ⟨r,hg,hr.1,v,hv,es,Laurels.relay he hh,hl⟩

theorem tape (s : State) (Q : Nat) : Review.Shows s (Focus.tape Q s) := by
  intro i hi
  rw [Focus.tape,List.length_map] at hi
  rw [Focus.tape,List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem_range] <;> rfl

theorem loops (hQ : 0<Q) (h : HighwayFrom s 0 Q v) :
    Lasso.Runs [] (Focus.tape Q s) s := by
  have hl : (Focus.tape Q s).length=Q := by rw [Focus.tape,List.length_map,List.length_range]
  apply (Lasso.runs_iff (by rwa [hl])).mpr
  refine ⟨by rw [List.nil_append];exact tape s Q, v, ?_⟩
  rwa [hl]

end LangtonsAnt.Bilateral.Active.Witness

/-!
# All lower pairs can be read from their own first period

The physical source may have any smaller period as well. Positive
length, not primitivity, is the required condition.
-/
namespace LangtonsAnt.Bilateral.Active.Witness
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Window Visible Uniform Optimum

variable {s r : State} {p v : Point} {u w : List Bool} {f : FiniteState}
  {i k q z Q P : Nat} {es : List Nat}

theorem complete (h : Pair k q Q) :
    ∃ w ∈ Focus.book Q, check k q w=true := by
  obtain ⟨s,hs,hQ,v,hg,es,he,hq⟩ := h
  let w := Focus.tape Q s
  have hl : w.length=Q := by rw [show w=Focus.tape Q s from rfl,
    Focus.tape,List.length_map,List.length_range]
  have hw : Lasso.Runs [] w s := loops hQ hg
  have hr : Lasso.Realizable [] w := ⟨by rwa [hl],s,hs.choose_spec.2.2.1,hw⟩
  have hi := flag_iff hr hw k
  have hm := Focus.entry w
  rw [hl] at hm
  refine ⟨w,hm,check_iff.mpr ⟨hr,(hi 0).mpr hs.cap,?_⟩⟩
  rw [phases,hl,← hq]
  exact Trace.size hi he

end LangtonsAnt.Bilateral.Active.Witness

/-!
# The exact Boolean lower certificate

A period of zero cannot pass, even for a requested sample size
of zero. No finite word is evaluated in this proof.
-/
namespace LangtonsAnt.Bilateral.Active.Witness
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Window Visible Uniform Optimum

variable {s r : State} {p v : Point} {u w : List Bool} {f : FiniteState}
  {i k q z Q P : Nat} {es : List Nat}

def lower (k q Q : Nat) :=
  (Focus.book Q).any (fun w => check k q w)

theorem lower_iff : lower k q Q=true ↔ Pair k q Q := by
  rw [lower,List.any_eq_true]
  refine ⟨?_,complete⟩
  rintro ⟨w,hw,hc⟩
  have hh := sound hc
  rwa [Trace.word_length hw] at hh

theorem rejected (k q : Nat) : lower k q 0=false := by
  apply Bool.eq_false_iff.mpr
  intro hh
  exact (Nat.lt_irrefl 0) (lower_iff.mp hh).positive

theorem price (hl : lower k q Q=true) (h : Rate (All k) z P) : q*P≤z*Q :=
  (lower_iff.mp hl).price h

end LangtonsAnt.Bilateral.Active.Witness
