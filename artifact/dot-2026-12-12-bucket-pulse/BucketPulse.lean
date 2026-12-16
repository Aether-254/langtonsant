import BucketBands
import PulseGrowth

/-!
# One-bit completion and simultaneous black-count verdicts

A candidate of period P requires only T+P−1 observations. If
the final bit is missing, try false and use it when possible;
otherwise use true. The two branches cannot both produce a
positive completion, even at different black counts.
-/
namespace LangtonsAnt.Oblique.Clock.Bucket.Press
open Review Lasso

def test (R T P : Nat) (xs : List Bool) : Span :=
  if T+P≤xs.length then permit R T P xs
  else if useful R T (xs++[false]) P then permit R T P (xs++[false])
  else permit R T P (xs++[true])

def single (R T P : Nat) (xs : List Bool) : Span × Span :=
  let w := test R T P xs
  (w,minus R xs w)

variable {R M N T P : Nat} {xs : List Bool} {b : Bool}

theorem rigid (hp : 0<P) (hn : T+P≤xs.length+1) : Rigid xs (Lag T P) := by
  rintro s _ ⟨v,hv⟩ t he
  constructor
  · rintro ⟨w,hw⟩
    exact Pulse.equal hp hv hw hn he
  · intro ht
    apply reads_iff.mp
    intro i hi
    rw [←ht,←ht,hv.reads_periodic hi]

theorem picked (hp : 0<P) (hn : T+P≤xs.length+1)
    (hw : May R M (xs++[b]) (Lag T P)) :
    May R N (xs++[b]) (Lag T P) ↔ May R N xs (Lag T P) := by
  constructor
  · rintro ⟨f,hf,hx,ha⟩
    exact ⟨f,hf,hx.trim,ha⟩
  · rintro ⟨g,hg,hy,hb⟩
    obtain ⟨f,_,hx,ha⟩ := hw
    have he := (rigid hp hn _ hx.trim ha _ (hx.trim.same hy)).mp hb
    exact ⟨g,hg,hx.transport (fun i _ => he i),hb⟩

theorem test_iff (hp : 0<P) (hn : T+P≤xs.length+1) :
    includes (test R T P xs) N=true ↔ May R N xs (Lag T P) := by
  unfold test
  split
  next h => exact permit_iff hp h
  next =>
    have hv : T+P≤(xs++[false]).length := by simpa using hn
    have ht : T+P≤(xs++[true]).length := by simpa using hn
    split
    next h =>
      obtain ⟨m,hw⟩ := (useful_iff hp hv).mp h
      exact (permit_iff hp hv).trans (picked hp hn hw)
    next h =>
      rw [permit_iff hp ht,split_may (R:=R) (N:=N) (xs:=xs)]
      exact ⟨.inr,fun hm => hm.resolve_left (fun ha => h ((useful_iff hp hv).mpr ⟨N,ha⟩))⟩

theorem single_iff (hp : 0<P) (hn : T+P≤xs.length+1) :
    Bands R xs (Lag T P) (single R T P xs) :=
  solution (rigid hp hn) (fun _ => test_iff hp hn)

#print axioms rigid
#print axioms picked
#print axioms test_iff
#print axioms single_iff
end LangtonsAnt.Oblique.Clock.Bucket.Press

/-!
# A cap on positive periods

Any realization in a count band has finite support. To use the
unrestricted rigidity interface, restrict the candidate language
to entire read words obtainable from a finite positive instance.
This changes neither verdict for a genuine finite board.
-/
namespace LangtonsAnt.Oblique.Clock.Bucket.Press
open Review Lasso

def Image (T K : Nat) (s : State) : Prop :=
  ∃ a : State, FiniteSupport a.board ∧ Within T K a ∧ ∀ i, readColor s i=readColor a i

def available (R T : Nat) (xs : List Bool) (i : Nat) : Bool :=
  let w := test R T (2*i) xs
  decide (w.1<w.2)

def choose (R T K : Nat) (xs : List Bool) : Span :=
  if K≤3 then (0,0) else
    match (List.range' 1 (K/2)).find? (available R T xs) with
    | none => (0,0)
    | some i => test R T (2*i) xs

def family (R T K : Nat) (xs : List Bool) : Span × Span :=
  let w := choose R T K xs
  (w,minus R xs w)

variable {R M N T P K i : Nat} {xs : List Bool} {s : State}

theorem physical (h : Image T K s) : Within T K s := by
  obtain ⟨a,_,⟨P,hp,hk,v,hv⟩,he⟩ := h
  refine ⟨P,hp,hk,reads_iff.mp ?_⟩
  intro j hj
  rw [he,he,hv.reads_periodic hj]

theorem concrete (f : FiniteState) : Image T K f.toState ↔ Within T K f.toState :=
  ⟨physical,fun h => ⟨f.toState,f.finiteSupport,h,fun _ => rfl⟩⟩

theorem rigid_image (hn : Pulse.Lock.guard T K≤xs.length) : Rigid xs (Image T K) := by
  rintro s _ ⟨a,ha,hv,he⟩ t ht
  constructor
  · rintro ⟨b,_,hw,hf⟩
    have hs : Same a b xs.length :=
      fun i hi => (he i).symm.trans ((ht i hi).trans (hf i))
    have hu := Pulse.Lock.bounded ha hv hw hn hs
    exact fun i => (he i).trans ((hu i).trans (hf i).symm)
  · intro hu
    exact ⟨a,ha,hv,fun i => (hu i).symm.trans (he i)⟩

theorem viable (hp : 0<i) (hn : T+2*i≤xs.length+1) :
    available R T xs i=true ↔ ∃ m, May R m xs (Lag T (2*i)) := by
  have hp' : 0<2*i := by omega
  constructor
  · intro h
    simp only [available,decide_eq_true_eq] at h
    exact ⟨(test R T (2*i) xs).1,(test_iff hp' hn).mp (decide_eq_true ⟨Nat.le_refl _,h⟩)⟩
  · rintro ⟨m,h⟩
    have he := (test_iff hp' hn).mpr h
    simp only [includes,decide_eq_true_eq] at he
    exact decide_eq_true (Nat.lt_of_le_of_lt he.1 he.2)

theorem stable (hp : 0<P) (hk : P≤K)
    (hn : Pulse.Lock.guard T K≤xs.length) (hl : T+P≤xs.length+1)
    (hw : May R M xs (Lag T P)) :
    May R N xs (Lag T P) ↔ May R N xs (Image T K) := by
  constructor
  · rintro ⟨g,hg,hy,hb⟩
    exact ⟨g,hg,hy,(concrete g).mpr ⟨P,hp,hk,hb⟩⟩
  · rintro ⟨g,hg,hy,hb⟩
    obtain ⟨f,_,hx,ha⟩ := hw
    have he := (rigid_image hn _ hx ((concrete f).mpr ⟨P,hp,hk,ha⟩)
      _ (hx.same hy)).mp hb
    exact ⟨g,hg,hy,(rigid hp hl _ hx ha _ (hx.same hy)).mpr he⟩

theorem choose_iff (hn : Pulse.Lock.guard T K≤xs.length) :
    includes (choose R T K xs) N=true ↔ May R N xs (Image T K) := by
  unfold choose
  split
  next hk =>
    refine ⟨by simp [includes],?_⟩
    rintro ⟨f,_,_,a,hf,⟨P,hp,ha,v,hv⟩,_⟩
    have := Pulse.Lock.sparse hf hp hv
    have := Pulse.price hv
    omega
  next hk =>
    have hl := hn
    unfold Pulse.Lock.guard Pulse.width at hl
    rw [ite_eq_right hk] at hl
    cases he : (List.range' 1 (K/2)).find? (available R T xs) with
    | none =>
      refine ⟨by simp [includes],?_⟩
      rintro ⟨f,hf,hx,h⟩
      obtain ⟨P,hp,ha,v,hv⟩ := (concrete f).mp h
      have hw := (Pulse.price hv).1
      have hr : May R N xs (Lag T (2*(P/2))) := by
        rw [hw]
        exact ⟨f,hf,hx,v,hv⟩
      have hh := List.find?_range'_eq_none.mp he (P/2) (by omega) (by omega)
      have hu := (viable (by omega : 0<P/2) (by omega : T+2*(P/2)≤xs.length+1)).mpr ⟨N,hr⟩
      rw [hu] at hh
      contradiction
    | some i =>
      rw [List.find?_range'_eq_some,List.mem_range'_1] at he
      obtain ⟨h,⟨hp,ha⟩,_⟩ := he
      have hh : T+2*i≤xs.length+1 := by omega
      obtain ⟨m,hw⟩ := (viable hp hh).mp h
      have hp' : 0<2*i := by omega
      exact (test_iff hp' hh).trans (stable hp' (by omega) hn hh hw)

theorem family_iff (hn : Pulse.Lock.guard T K≤xs.length) :
    Bands R xs (Within T K) (family R T K xs) := by
  have h := solution (rigid_image hn) (v:=choose R T K xs) (fun _ => choose_iff hn)
  intro n
  constructor
  · exact (h n).1.trans (by unfold May;simp only [concrete])
  · exact (h n).2.trans (by unfold May Against;simp only [concrete])

#print axioms physical
#print axioms concrete
#print axioms rigid_image
#print axioms choose_iff
#print axioms family_iff
end LangtonsAnt.Oblique.Clock.Bucket.Press

/-!
# Shorter prefixes

For one fixed black count the same threshold bounds how many
unknown bits the existing exact branch search must ever append.
A failed feasible-count or candidate-period test prunes the branch.
-/
namespace LangtonsAnt.Oblique.Clock.Bucket.Press
open Review Lasso

def lookup (N : Nat) (w : Span × Span) := (includes w.1 N,includes w.2 N)

def judge (R N T P : Nat) (xs : List Bool) :=
  branch R N (fun ys => lookup N (single R T P ys)) (accepts R N)
    (T+P-1-xs.length) xs

def rangeJudge (R N T K : Nat) (xs : List Bool) :=
  branch R N (fun ys => lookup N (family R T K ys)) (might R N T K)
    (Pulse.Lock.guard T K-xs.length) xs

variable {R N T P K : Nat} {xs : List Bool}

theorem judge_iff (hp : 0<P) :
    Verdict R N xs (Lag T P) (judge R N T P xs) := by
  refine branch_iff (d:=T+P-1) ?_ ?_ (by omega)
  · intro ys hy
    exact single_iff (R:=R) hp (by omega : T+P≤ys.length+1) N
  · rintro ys ⟨f,hf,hx,_⟩
    exact accepts_iff.mpr ⟨f,hf,hx⟩

theorem rangeJudge_iff : Verdict R N xs (Within T K) (rangeJudge R N T K xs) := by
  refine branch_iff (d:=Pulse.Lock.guard T K) ?_ (fun _ => might_of) (by omega)
  intro ys hy
  exact family_iff (R:=R) hy N

#print axioms judge_iff
#print axioms rangeJudge_iff

#eval single 1000000 0 104 (highwayWord.take 103)
#eval family 1000000 0 105 (highwayWord++highwayWord.take 98)
#eval rangeJudge 0 0 700 3 []
#eval judge 6 16 0 104 (highwayWord.take 102)
end LangtonsAnt.Oblique.Clock.Bucket.Press
