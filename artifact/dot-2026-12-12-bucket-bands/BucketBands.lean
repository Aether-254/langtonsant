import BucketForecast

/-!
# The two endpoints of the feasible count interval

This section works for any predicate whose positive completions
(if any) have a common infinite read tape, and which is preserved
by equality of the tape. It does not infer full-tape equality
among negative completions.
-/
namespace LangtonsAnt.Oblique.Clock.Bucket
open Ink Review Lasso Chord Chord.Tripod

def lower (R : Nat) (xs : List Bool) := owed R xs true
def upper (R : Nat) (xs : List Bool) := area R - owed R xs false

def Rigid (xs : List Bool) (A : State → Prop) : Prop :=
  ∀ s, Shows s xs → A s → ∀ t, Same s t xs.length →
    (A t ↔ ∀ j, readColor s j=readColor t j)

def Against (A : State → Prop) : State → Prop := fun s => ¬ A s

variable {R N M T P K : Nat} {xs : List Bool} {A : State → Prop}
  {f g : FiniteState}

theorem ordered (h : feasible R xs=true) :
    lower R xs≤upper R xs ∧ upper R xs+owed R xs false=area R := by
  obtain ⟨s,_,hx⟩ := feasible_iff.mp h
  have he := prices s R xs.length
  unfold lower upper
  rw [due hx,due hx]
  omega

theorem counts :
    Compatible R N xs ↔ feasible R xs=true ∧ lower R xs≤N ∧ N≤upper R xs := by
  rw [Bucket.range,←feasible_iff]
  constructor
  · rintro ⟨h,hl,hu⟩
    exact ⟨h,hl,by unfold upper;omega⟩
  · rintro ⟨h,hl,hu⟩
    have := (ordered h).2
    exact ⟨h,hl,by omega⟩

theorem endpoints (h : feasible R xs=true) :
    Compatible R (lower R xs) xs ∧ Compatible R (upper R xs) xs :=
  ⟨counts.mpr ⟨h,Nat.le_refl _,(ordered h).1⟩,counts.mpr ⟨h,(ordered h).1,Nat.le_refl _⟩⟩

theorem minimum (hf : Good R (lower R xs) f) (hx : Shows f.toState xs) :
    Spent f.toState R xs.length true := by
  rw [spent_iff,(capacity hf).1,lower,due hx]

theorem maximum (hf : Good R (upper R xs) f) (hx : Shows f.toState xs) :
    Spent f.toState R xs.length false := by
  have hu := (ordered ((counts.mp ⟨f,hf,hx⟩).1)).2
  have hc := (capacity hf).2
  rw [spent_iff,←due hx]
  omega

/-- Agreement of one minimum and one maximum completion forces
    agreement of every completion, even across counts and poses. -/
theorem bracket (hf : Good R (lower R xs) f) (hx : Shows f.toState xs)
    (hg : Good R (upper R xs) g) (hy : Shows g.toState xs)
    (he : ∀ j, readColor f.toState j=readColor g.toState j) :
    Covered f.toState R xs.length := by
  have black := minimum hf hx
  have white := maximum hg hy
  intro i hi
  obtain ⟨j,hj,hmin⟩ := exists_first_nat
    (fun j => (run f.toState j).pos=(run f.toState i).pos) ⟨i,rfl⟩
  have first : First f.toState j :=
    fun k hk heq => hmin k hk (heq.trans hj)
  have moved := first.move he
  cases hb : f.toState.board (run f.toState i).pos with
  | true => exact black _ hi hb
  | false =>
    have hw : g.toState.board (run g.toState j).pos=false := by
      rw [←moved.ink,←he,first.ink,hj,hb]
    have hr : Near g.toState.pos (run g.toState j).pos R := by
      rw [←frame_near,←funext he,frame_near,hj]
      exact hi
    obtain ⟨k,hk,hq⟩ := white _ hr hw
    have := Nat.le_of_not_lt (fun ht => moved k ht hq)
    exact ⟨j,by omega,hj⟩

theorem ends_positive (hr : Rigid xs A) (ha : May R (lower R xs) xs A)
    (hb : May R (upper R xs) xs A) : ¬May R N xs (Against A) := by
  obtain ⟨f,hf,hx,hp⟩ := ha
  obtain ⟨g,hg,hy,hq⟩ := hb
  have hc := bracket hf hx hg hy ((hr _ hx hp _ (hx.same hy)).mp hq)
  rintro ⟨u,hu,hz,hn⟩
  exact hn ((hr _ hx hp _ (hx.same hz)).mpr (hc.certain hf.box _ hu.box (hx.same hz)))

theorem decisive (hr : Rigid xs A) (ha : May R N xs A)
    (hn : N=lower R xs ∨ N=upper R xs) : ¬May R N xs (Against A) := by
  obtain ⟨f,hf,hx,hp⟩ := ha
  intro h
  apply (alternatives hx (hr _ hx hp)).mp h
  rw [locked_iff hf]
  rcases hn with e|e <;> subst N
  · exact .inr (.inl (minimum hf hx))
  · exact .inr (.inr (maximum hf hx))

theorem extremes (hr : Rigid xs A) (h : feasible R xs=true) :
    (∀ N, ¬May R N xs (Against A)) ↔
    May R (lower R xs) xs A ∧ May R (upper R xs) xs A := by
  refine ⟨?_,fun he _ => ends_positive hr he.1 he.2⟩
  intro hn
  have pos {M : Nat} (he : Compatible R M xs) : May R M xs A := by
    obtain ⟨f,hf,hx⟩ := he
    exact ⟨f,hf,hx,Classical.byContradiction (fun e => hn M ⟨f,hf,hx,e⟩)⟩
  exact ⟨pos (endpoints h).1,pos (endpoints h).2⟩

#print axioms counts
#print axioms bracket
#print axioms ends_positive
#print axioms decisive
#print axioms extremes
end LangtonsAnt.Oblique.Clock.Bucket

/-!
# A pair of half-open intervals

A bound `(a,b)` denotes the natural counts a≤N<b. In particular,
(0,0) represents the empty set. Given the interval of positive
counts, the interval of negative counts needs no other lasso scan.
-/
namespace LangtonsAnt.Oblique.Clock.Bucket
open Ink Review Lasso

abbrev Span := Nat × Nat

def includes (v : Span) (N : Nat) := decide (v.1≤N ∧ N<v.2)

def minus (R : Nat) (xs : List Bool) (v : Span) : Span :=
  let a := lower R xs
  let b := upper R xs
  if feasible R xs && !(includes v a && includes v b) then
    (if includes v a then a+1 else a, if includes v b then b else b+1)
  else (0,0)

def Bands (R : Nat) (xs : List Bool) (A : State → Prop) (z : Span × Span) : Prop :=
  ∀ N, (includes z.1 N=true ↔ May R N xs A) ∧
    (includes z.2 N=true ↔ May R N xs (Against A))

variable {R N T P K : Nat} {xs : List Bool} {A : State → Prop} {v : Span}

theorem negative (hr : Rigid xs A) :
    May R N xs (Against A) ↔ Compatible R N xs ∧
      ¬(May R (lower R xs) xs A ∧ May R (upper R xs) xs A) ∧
      (N=lower R xs → ¬May R N xs A) ∧ (N=upper R xs → ¬May R N xs A) := by
  constructor
  · intro hn
    refine ⟨?_,fun h => ends_positive hr h.1 h.2 hn,
      fun e h => decisive hr h (.inl e) hn,fun e h => decisive hr h (.inr e) hn⟩
    obtain ⟨f,hf,hx,_⟩ := hn
    exact ⟨f,hf,hx⟩
  · rintro ⟨hm,hbad,hl,hu⟩
    obtain ⟨f,hf,hx⟩ := hm
    by_cases he : A f.toState
    · have hp : May R N xs A := ⟨f,hf,hx,he⟩
      have hn := (counts.mp (show Compatible R N xs from ⟨f,hf,hx⟩)).1
      apply (alternatives hx (hr _ hx he)).mpr
      rw [locked_prices hf hx]
      rintro (hc|hd|hw)
      · apply hbad
        apply (extremes hr hn).mp
        rintro M ⟨g,hg,hy,hg'⟩
        exact hg' ((hr _ hx he _ (hx.same hy)).mpr (hc.certain hf.box _ hg.box (hx.same hy)))
      · exact hl hd.symm hp
      · exact hu (by unfold upper;omega) hp
    · exact ⟨f,hf,hx,he⟩

theorem solution (hr : Rigid xs A) (hp : ∀ m, includes v m=true ↔ May R m xs A) :
    Bands R xs A (v,minus R xs v) := by
  intro n
  refine ⟨hp n,?_⟩
  change includes (minus R xs v) n=true ↔ _
  rw [negative hr,counts,←hp,←hp,←hp]
  unfold minus
  dsimp only
  split
  next h =>
    rw [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Bool.and_eq_true] at h
    have flat :
        includes (if includes v (lower R xs) then lower R xs+1 else lower R xs,
          if includes v (upper R xs) then upper R xs else upper R xs+1) n=true ↔
        (lower R xs≤n ∧ n≤upper R xs) ∧
          (n=lower R xs → ¬includes v n=true) ∧ (n=upper R xs → ¬includes v n=true) := by
      simp only [includes,decide_eq_true_eq]
      split <;> split <;> omega
    rw [flat]
    constructor
    · rintro ⟨⟨hl,hu⟩,hx⟩
      exact ⟨⟨h.1,hl,hu⟩,h.2,hx⟩
    · rintro ⟨⟨_,hl,hu⟩,_,hx⟩
      exact ⟨⟨hl,hu⟩,hx⟩
  next h =>
    rw [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Bool.and_eq_true] at h
    constructor
    · intro he
      exact False.elim (Nat.not_lt_zero n (of_decide_eq_true he).2)
    · rintro ⟨⟨hf,_⟩,he,_⟩
      exact False.elim (h ⟨hf,he⟩)

theorem empty (h : feasible R xs=false) (A : State → Prop) :
    ¬May R N xs A := by
  rintro ⟨f,hf,hx,_⟩
  have hf' := feasible_iff.mpr (show Realized R xs from ⟨f.toState,hf.box,hx⟩)
  rw [h] at hf'
  contradiction

theorem singleton (hr : Rigid xs A) (h : feasible R xs=true)
    (he : lower R xs=upper R xs) :
    (May R (lower R xs) xs A ∧ ¬May R (lower R xs) xs (Against A)) ∨
    (May R (lower R xs) xs (Against A) ∧ ¬May R (lower R xs) xs A) := by
  have hu : Compatible R (upper R xs) xs := (endpoints h).2
  rw [←he] at hu
  by_cases ha : May R (lower R xs) xs A
  · exact .inl ⟨ha,decisive hr ha (.inl rfl)⟩
  · obtain ⟨f,hf,hx⟩ := hu
    exact .inr ⟨⟨f,hf,hx,fun e => ha ⟨f,hf,hx,e⟩⟩,ha⟩

#print axioms negative
#print axioms solution
#print axioms empty
#print axioms singleton
end LangtonsAnt.Oblique.Clock.Bucket

/-!
# Evaluate every exact budget at once

A given lag needs one full candidate block. A bounded family
needs the two-block uniqueness threshold. In the latter case
all viable lags describe the same tape, so the first viable
interval is already the entire positive count set.
-/
namespace LangtonsAnt.Oblique.Clock.Bucket
open Review Lasso

def permit (R T P : Nat) (xs : List Bool) : Span :=
  if fits T P xs then
    match quickMenu (start T P xs) (cycle T P xs) R with
    | some (a,b) => (a,b+1)
    | none => (0,0)
  else (0,0)

def useful (R T : Nat) (xs : List Bool) (P : Nat) : Bool :=
  let v := permit R T P xs
  decide (v.1<v.2)

def firstRange (R T K : Nat) (xs : List Bool) : Span :=
  match (List.range' 1 K).find? (useful R T xs) with
  | none => (0,0)
  | some P => permit R T P xs

def forecast (R T P : Nat) (xs : List Bool) : Span × Span :=
  let v := permit R T P xs
  (v,minus R xs v)

def family (R T K : Nat) (xs : List Bool) : Span × Span :=
  let v := firstRange R T K xs
  (v,minus R xs v)

variable {R N M T P K : Nat} {xs : List Bool}

theorem rigid_lag (hp : 0<P) (hn : T+P≤xs.length) : Rigid xs (Lag T P) := by
  rintro s _ ⟨v,hv⟩ t he
  constructor
  · rintro ⟨w,hw⟩
    exact one_block hp hv hw hn he
  · intro ht
    apply reads_iff.mp
    intro i hi
    rw [←ht,←ht,hv.reads_periodic hi]

theorem rigid_within (hn : T+K+K≤xs.length) : Rigid xs (Within T K) := by
  rintro s _ ⟨P,hp,hk,v,hv⟩ t he
  constructor
  · rintro ⟨Q,hq,hy,w,hw⟩
    exact two_blocks hp hq hv hw (by omega) he
  · intro ht
    refine ⟨P,hp,hk,reads_iff.mp ?_⟩
    intro i hi
    rw [←ht,←ht,hv.reads_periodic hi]

theorem permit_iff (hp : 0<P) (hn : T+P≤xs.length) :
    includes (permit R T P xs) N=true ↔ May R N xs (Lag T P) := by
  rw [←approves_iff hp hn]
  unfold permit approves
  cases fits T P xs with
  | false => simp [includes]
  | true =>
    cases quickMenu (start T P xs) (cycle T P xs) R with
    | none => simp [includes]
    | some ab =>
      obtain ⟨a,b⟩ := ab
      simp [includes,Option.any,Nat.lt_succ_iff]

theorem useful_iff (hp : 0<P) (hn : T+P≤xs.length) :
    useful R T xs P=true ↔ ∃ n, May R n xs (Lag T P) := by
  constructor
  · intro h
    simp only [useful,decide_eq_true_eq] at h
    exact ⟨(permit R T P xs).1,(permit_iff hp hn).mp
      (decide_eq_true ⟨Nat.le_refl _,h⟩)⟩
  · rintro ⟨n,h⟩
    have he := (permit_iff hp hn).mpr h
    simp only [includes,decide_eq_true_eq] at he
    exact decide_eq_true (Nat.lt_of_le_of_lt he.1 he.2)

theorem stable (hp : 0<P) (hk : P≤K) (hn : T+K+K≤xs.length)
    (hw : May R M xs (Lag T P)) :
    May R N xs (Lag T P) ↔ May R N xs (Within T K) := by
  constructor
  · rintro ⟨g,hg,hy,ha⟩
    exact ⟨g,hg,hy,P,hp,hk,ha⟩
  · rintro ⟨g,hg,hy,ha⟩
    obtain ⟨f,_,hx,hl⟩ := hw
    have he := (rigid_within hn _ hx ⟨P,hp,hk,hl⟩ _ (hx.same hy)).mp ha
    exact ⟨g,hg,hy,(rigid_lag hp (by omega : T+P≤xs.length) _ hx hl _ (hx.same hy)).mpr he⟩

theorem firstRange_iff (hn : T+K+K≤xs.length) :
    includes (firstRange R T K xs) N=true ↔ May R N xs (Within T K) := by
  unfold firstRange
  cases he : (List.range' 1 K).find? (useful R T xs) with
  | none =>
    refine ⟨by simp [includes],?_⟩
    rintro ⟨f,hf,hx,P,hp,hk,hl⟩
    have hh := List.find?_range'_eq_none.mp he P hp (by omega)
    have hu := (useful_iff hp (by omega : T+P≤xs.length)).mpr ⟨N,f,hf,hx,hl⟩
    rw [hu] at hh
    contradiction
  | some P =>
    rw [List.find?_range'_eq_some,List.mem_range'_1] at he
    obtain ⟨h,⟨hp,hk⟩,_⟩ := he
    have hl : T+P≤xs.length := by omega
    obtain ⟨m,hw⟩ := (useful_iff hp hl).mp h
    exact (permit_iff hp hl).trans (stable hp (by omega) hn hw)

theorem forecast_iff (hp : 0<P) (hn : T+P≤xs.length) :
    Bands R xs (Lag T P) (forecast R T P xs) :=
  solution (rigid_lag hp hn) (fun _ => permit_iff hp hn)

theorem family_iff (hn : T+K+K≤xs.length) :
    Bands R xs (Within T K) (family R T K xs) :=
  solution (rigid_within hn) (fun _ => firstRange_iff hn)

#print axioms rigid_lag
#print axioms rigid_within
#print axioms stable
#print axioms forecast_iff
#print axioms family_iff

#eval forecast 0 0 1 [false]
#eval forecast 0 0 1 [true,true]
#eval family 0 0 0 []
#eval forecast 6 0 104 highwayWord
#eval forecast 1000000 0 104 highwayWord
end LangtonsAnt.Oblique.Clock.Bucket
