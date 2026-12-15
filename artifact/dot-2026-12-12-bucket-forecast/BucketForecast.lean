import BucketPrefix
import LassoCensus

/-!
# The one-block part of the exact-count test

A complete supplied candidate block prescribes just one possible
continuation. A lasso menu decides its realizability at exactly N
marks. This step does not forecast a long periodic tape.
-/
namespace LangtonsAnt.Oblique.Clock.Bucket
open Review Lasso

def May (R N : Nat) (xs : List Bool) (A : State → Prop) : Prop :=
  ∃ f, Good R N f ∧ Shows f.toState xs ∧ A f.toState

def Verdict (R N : Nat) (xs : List Bool) (A : State → Prop) (z : Bool × Bool) : Prop :=
  (z.1=true ↔ May R N xs A) ∧ (z.2=true ↔ May R N xs (fun s => ¬A s))

def start (T P : Nat) (xs : List Bool) := (xs.take (T+P)).take T
def cycle (T P : Nat) (xs : List Bool) := (xs.take (T+P)).drop T

def approves (R N T P : Nat) (xs : List Bool) :=
  fits T P xs && (quickMenu (start T P xs) (cycle T P xs) R).any fun ab =>
    decide (ab.1≤N ∧ N≤ab.2)

variable {s : State} {R N T P : Nat} {xs u w : List Bool}

theorem sizes (hn : T+P≤xs.length) :
    (start T P xs).length=T ∧ (cycle T P xs).length=P := by
  simp only [start,cycle,List.length_take,List.length_drop]
  omega

theorem output (hp : 0<P) (hn : T+P≤xs.length) :
    emit (start T P xs) (cycle T P xs)=delayed T P xs := by
  rw [emit,(sizes hn).1,(sizes hn).2]
  have hs : start T P xs++cycle T P xs=xs.take (T+P) := List.take_append_drop _ _
  rw [hs]
  funext i
  unfold delayed
  split
  · rw [List.getElem?_take_of_lt (by omega)]
  · have := Nat.mod_lt (i-T) hp
    rw [List.getElem?_take_of_lt (by omega)]

theorem implies (hp : 0<P) (hn : T+P≤xs.length) :
    Shows s xs ∧ Lag T P s ↔ fits T P xs=true ∧ Runs (start T P xs) (cycle T P xs) s := by
  rw [fits_iff,Runs,output hp hn]
  constructor
  · rintro ⟨hx,v,hv⟩
    rw [delayed_eq (xs:=xs) hp hv (fun i hi => hx _ (by omega))]
    exact ⟨hx,fun _ => rfl⟩
  · rintro ⟨hf,hr⟩
    have hh : Runs (start T P xs) (cycle T P xs) s := by
      rw [Runs,output hp hn]
      exact hr
    have hg := hh.lag
    rw [(sizes hn).1,(sizes hn).2] at hg
    exact ⟨fun i hi => (hf i hi).trans (congrArg some (hr i).symm),hg⟩

theorem any_iff : ((quickMenu u w R).any fun ab => decide (ab.1≤N ∧ N≤ab.2))=true ↔
    Attains u w R N := by
  rw [quick_spec]
  cases h : quickMenu u w R with
  | none => simp
  | some ab =>
    obtain ⟨a,b⟩ := ab
    change decide (a≤N ∧ N≤b)=true ↔ _
    rw [decide_eq_true_eq]
    constructor
    · exact fun he => ⟨a,b,rfl,he⟩
    · rintro ⟨x,y,he,hx,hy⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
      exact ⟨hx,hy⟩

theorem approves_iff (hp : 0<P) (hn : T+P≤xs.length) :
    approves R N T P xs=true ↔ May R N xs (Lag T P) := by
  rw [approves,Bool.and_eq_true,any_iff]
  constructor
  · rintro ⟨ht,_,f,hd,hs,hl,hr⟩
    exact ⟨f,⟨hd,hs,hl⟩,(implies hp hn).mpr ⟨ht,hr⟩⟩
  · rintro ⟨f,hf,hh⟩
    obtain ⟨ht,hr⟩ := (implies hp hn).mp hh
    exact ⟨ht,by rw [(sizes hn).2];exact hp,f,hf.unique,hf.size,hf.box,hr⟩

#print axioms output
#print axioms implies
#print axioms any_iff
#print axioms approves_iff
end LangtonsAnt.Oblique.Clock.Bucket

/-!
# Exact answers after a long enough observation

With a positive completion available, the second flag can be
true only when some black and some white slot remain free and
the ordinary last-portal threshold has not been reached. These
conditions suffice by exchanging one mark.
-/
namespace LangtonsAnt.Oblique.Clock.Bucket
open Review Lasso

def no (R N : Nat) (xs : List Bool) := (false,accepts R N xs)
def yes (R N T P : Nat) (xs : List Bool) :=
  (true,decide (owed R xs true<N ∧ N+owed R xs false<area R ∧
    xs.length<Growth.quick R T P xs))

def complete (R N T P : Nat) (xs : List Bool) :=
  if approves R N T P xs then yes R N T P xs else no R N xs

def several (R N T K : Nat) (xs : List Bool) :=
  match (List.range' 1 K).find? (fun P => approves R N T P xs) with
  | none => no R N xs
  | some P => yes R N T P xs

variable {s : State} {f : FiniteState} {R N T P K : Nat} {xs : List Bool} {v : Point}
  {A : State → Prop}

theorem no_iff (hn : ¬May R N xs A) : Verdict R N xs A (no R N xs) := by
  constructor
  · exact ⟨by simp [no],fun h => (hn h).elim⟩
  · change accepts R N xs=true ↔ _
    rw [accepts_iff]
    exact ⟨fun ⟨f,hf,hx⟩ => ⟨f,hf,hx,fun ha => hn ⟨f,hf,hx,ha⟩⟩,
      fun ⟨f,hf,hx,_⟩ => ⟨f,hf,hx⟩⟩

theorem alternatives (hx : Shows f.toState xs)
    (ha : ∀ t, Same f.toState t xs.length →
      (A t ↔ ∀ i, readColor f.toState i=readColor t i)) :
    May R N xs (fun t => ¬A t) ↔ ¬Locked R N f xs.length := by
  constructor
  · rintro ⟨g,hg,hy,hn⟩ hl
    exact hn ((ha _ (hx.same hy)).mpr (hl g hg (hx.same hy)))
  · intro hl
    apply Classical.byContradiction
    intro hm
    apply hl
    intro g hg he
    apply (ha g.toState he).mp
    exact Classical.byContradiction (fun h => hm ⟨g,hg,hx.transport he,h⟩)

theorem yes_iff (hf : Good R N f) (hx : Shows f.toState xs)
    (hp : 0<P) (hn : T+P≤xs.length) (h : HighwayFrom f.toState T P v)
    (ha : ∀ t, Same f.toState t xs.length →
      (A t ↔ ∀ i, readColor f.toState i=readColor t i)) :
    Verdict R N xs A (yes R N T P xs) := by
  have he := Growth.quick_iff (R:=R) hp h
    (fun j hj => hx j (by omega)) xs.length
  have hs : Same f.toState f.toState xs.length := fun _ _ => rfl
  constructor
  · exact ⟨fun _ => ⟨f,hf,hx,(ha _ hs).mpr (fun _ => rfl)⟩,fun _ => rfl⟩
  · change decide (owed R xs true<N ∧ N+owed R xs false<area R ∧
        xs.length<Growth.quick R T P xs)=true ↔ _
    rw [decide_eq_true_eq,alternatives hx ha,locked_prices hf hx,←he]
    have := limits hf hx
    omega

theorem complete_iff (hp : 0<P) (hn : T+P≤xs.length) :
    Verdict R N xs (Lag T P) (complete R N T P xs) := by
  unfold complete
  split
  next h =>
    obtain ⟨f,hf,hx,v,hv⟩ := (approves_iff hp hn).mp h
    refine yes_iff hf hx hp hn hv ?_
    intro t he
    constructor
    · rintro ⟨w,hw⟩
      exact one_block hp hv hw hn he
    · intro ht
      apply reads_iff.mp
      intro i hi
      rw [←ht,←ht,hv.reads_periodic hi]
  next h => exact no_iff fun e => h ((approves_iff hp hn).mpr e)

theorem several_iff (hn : T+K+K≤xs.length) :
    Verdict R N xs (Within T K) (several R N T K xs) := by
  unfold several
  cases he : (List.range' 1 K).find? (fun P => approves R N T P xs) with
  | none =>
    apply no_iff
    rintro ⟨f,hf,hx,P,hp,hk,hg⟩
    have hh := List.find?_range'_eq_none.mp he P hp (by omega)
    have hu := (approves_iff hp (by omega : T+P≤xs.length)).mpr ⟨f,hf,hx,hg⟩
    rw [hu] at hh
    contradiction
  | some P =>
    rw [List.find?_range'_eq_some,List.mem_range'_1] at he
    obtain ⟨h,⟨hp,hk⟩,_⟩ := he
    have hl : T+P≤xs.length := by omega
    obtain ⟨f,hf,hx,v,hv⟩ := (approves_iff hp hl).mp h
    refine yes_iff hf hx hp hl hv ?_
    intro t hm
    constructor
    · rintro ⟨Q,hq,hy,w,hw⟩
      exact two_blocks hp hq hv hw (by omega) hm
    · intro ht
      refine ⟨P,hp,by omega,reads_iff.mp ?_⟩
      intro i hi
      rw [←ht,←ht,hv.reads_periodic hi]

#print axioms no_iff
#print axioms yes_iff
#print axioms complete_iff
#print axioms several_iff
end LangtonsAnt.Oblique.Clock.Bucket

/-!
# Prefixes of arbitrary length

Search only the missing bits needed to reach the agreement
threshold. Reject infeasible prefixes and stop early on a negative
verdict if all candidate periods have already failed.
-/
namespace LangtonsAnt.Oblique.Clock.Bucket
open Review

def branch (R N : Nat) (g : List Bool → Bool × Bool) (live : List Bool → Bool) :
    Nat → List Bool → Bool × Bool
  | 0,xs => g xs
  | k+1,xs =>
    if live xs then
      Review.join (branch R N g live k (xs++[false])) (branch R N g live k (xs++[true]))
    else no R N xs

def might (R N T K : Nat) (xs : List Bool) : Bool :=
  accepts R N xs && (List.range' 1 K).any fun P =>
    decide (xs.length<T+P) || approves R N T P xs

def judge (R N T P : Nat) (xs : List Bool) : Bool × Bool :=
  branch R N (complete R N T P) (accepts R N) (T+P-xs.length) xs

def rangeJudge (R N T K : Nat) (xs : List Bool) : Bool × Bool :=
  branch R N (several R N T K) (might R N T K) (T+K+K-xs.length) xs

variable {R N T P K n d : Nat} {xs : List Bool}
  {A : State → Prop} {g : List Bool → Bool × Bool} {live : List Bool → Bool}

theorem split_may (A : State → Prop) :
    May R N xs A ↔ May R N (xs++[false]) A ∨ May R N (xs++[true]) A := by
  constructor
  · rintro ⟨f,hf,hx,h⟩
    have he := hx.grow
    cases hb : readColor f.toState xs.length <;> rw [hb] at he
    · exact .inl ⟨f,hf,he,h⟩
    · exact .inr ⟨f,hf,he,h⟩
  · rintro (⟨f,hf,hx,h⟩|⟨f,hf,hx,h⟩) <;> exact ⟨f,hf,hx.trim,h⟩

theorem might_of (h : May R N xs (Within T K)) : might R N T K xs=true := by
  obtain ⟨f,hf,hx,P,hp,hk,hg⟩ := h
  rw [might,Bool.and_eq_true,accepts_iff,List.any_eq_true]
  refine ⟨⟨f,hf,hx⟩,P,List.mem_range'_1.mpr ⟨hp,by omega⟩,?_⟩
  rw [Bool.or_eq_true,decide_eq_true_eq]
  by_cases hn : T+P≤xs.length
  · exact .inr ((approves_iff hp hn).mpr ⟨f,hf,hx,hg⟩)
  · exact .inl (by omega)

theorem branch_iff (h : ∀ ys, d≤ys.length → Verdict R N ys A (g ys))
    (h₀ : ∀ ys, May R N ys A → live ys=true) (hn : d≤n+xs.length) :
    Verdict R N xs A (branch R N g live n xs) := by
  induction n generalizing xs with
  | zero => exact h xs (by omega)
  | succ n ih =>
    rw [branch]
    split
    next =>
      have a := ih (xs:=xs++[false]) (by simp;omega)
      have b := ih (xs:=xs++[true]) (by simp;omega)
      constructor
      · simp only [Review.join,Bool.or_eq_true,a.1,b.1,←split_may]
      · simp only [Review.join,Bool.or_eq_true,a.2,b.2,←split_may]
    next e => exact no_iff fun h => e (h₀ xs h)

theorem judge_iff (hp : 0<P) : Verdict R N xs (Lag T P) (judge R N T P xs) := by
  refine branch_iff (d:=T+P) (fun _ => complete_iff hp) ?_ (by omega)
  rintro ys ⟨f,hf,hx,_⟩
  exact accepts_iff.mpr ⟨f,hf,hx⟩

theorem rangeJudge_iff : Verdict R N xs (Within T K) (rangeJudge R N T K xs) :=
  branch_iff (d:=T+K+K) (fun _ => several_iff) (fun _ => might_of) (by omega)

#print axioms split_may
#print axioms might_of
#print axioms branch_iff
#print axioms judge_iff
#print axioms rangeJudge_iff

#eval judge 0 1 0 3 []
#eval judge 0 1 0 3 [false]
#eval rangeJudge 0 1 0 0 []
#eval judge 6 16 0 104 highwayWord
#eval judge 6 23 0 104 highwayWord
#eval judge 1000000 16 0 104 highwayWord
#eval judge 1000000 23 0 104 highwayWord
end LangtonsAnt.Oblique.Clock.Bucket
