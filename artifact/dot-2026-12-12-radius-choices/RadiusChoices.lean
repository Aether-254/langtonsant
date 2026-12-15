import LastPortal

/-!
# Is a finite binary string a possible read tape?

No promise about the input is needed. At each site allow one or
both current colors, independently of the other sites. A reading
fixes just that site's next color. Soundness builds a board for
the entire tape by undoing the first flip of a realization of
the remaining tape.
-/
namespace LangtonsAnt.Oblique.Clock.Review
open Chord Chord.Tripod

def Shows (s : State) (xs : List Bool) : Prop :=
  ∀ i, i<xs.length → xs[i]?=some (readColor s i)

def Can (R : Nat) (xs : List Bool) (A : State → Prop) : Prop :=
  ∃ s, Local s R ∧ Shows s xs ∧ A s

def Realized (R : Nat) (xs : List Bool) : Prop := ∃ s, Local s R ∧ Shows s xs

abbrev Rule := Point → Bool → Bool
def Allows (r : Rule) (a : Board) : Prop := ∀ p, r p (a p)=true
def Free (r : Rule) : Prop := ∃ a, Allows r a

def record (r : Rule) (p : Point) (b : Bool) : Rule :=
  fun q c => if q=p then c == (!b) else r q c

def check : Rule → Point → Direction → List Bool → Bool
  | _,_,_,[] => true
  | r,p,d,b::bs =>
    let e := turn b d
    r p b && check (record r p b) (move p e) e bs

def box (R : Nat) : Rule :=
  fun p b => (!b) || decide (mag p.1≤R ∧ mag p.2≤R)

def feasible (R : Nat) (xs : List Bool) := check (box R) (0,0) .north xs

variable {s t : State} {r : Rule} {R i : Nat} {xs : List Bool}
  {p : Point} {d : Direction} {b : Bool} {a : Board}

theorem Shows.same (h : Shows s xs) (g : Shows t xs) : Same s t xs.length :=
  fun i hi => Option.some.inj ((h i hi).symm.trans (g i hi))

theorem Shows.transport (h : Shows s xs) (he : Same s t xs.length) : Shows t xs :=
  fun i hi => (h i hi).trans (congrArg some (he i hi))

private theorem shifted (s : State) (i : Nat) : readColor s (i+1)=readColor (step s) i := by
  change readColor s (i+1)=readColor (run s 1) i
  unfold readColor
  rw [←run_add,Nat.add_comm]

theorem shows_cons : Shows s (b::xs) ↔ s.board s.pos=b ∧ Shows (step s) xs := by
  constructor
  · intro h
    have hh := h 0 (by simp)
    change some b=some (s.board s.pos) at hh
    refine ⟨(Option.some.inj hh).symm,?_⟩
    intro i hi
    have he := h (i+1) (Nat.succ_lt_succ hi)
    rwa [List.getElem?_cons_succ,shifted] at he
  · rintro ⟨he,h⟩ (_|i) hi
    · change some b=some (s.board s.pos)
      rw [he]
    · rw [List.getElem?_cons_succ,shifted]
      exact h i (Nat.lt_of_succ_lt_succ hi)

theorem Free.recorded (h : Free r) (p : Point) (b : Bool) : Free (record r p b) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨fun q => if q=p then !b else a q,?_⟩
  intro q
  by_cases e : q=p
  · simp [record,e]
  · simpa [record,e] using ha q

theorem check_iff (hr : Free r) :
    check r p d xs=true ↔ ∃ a : Board, Allows r a ∧ Shows ⟨a,p,d⟩ xs := by
  induction xs generalizing r p d with
  | nil =>
    obtain ⟨a,ha⟩ := hr
    exact ⟨fun _ => ⟨a,ha,fun i hi => (Nat.not_lt_zero i hi).elim⟩,fun _ => rfl⟩
  | cons b bs ih =>
    rw [check,Bool.and_eq_true,ih (hr.recorded p b)]
    constructor
    · rintro ⟨h₀,a,ha,hx⟩
      have hb : a p=(!b) := by simpa [record] using ha p
      have he : flip a p p=b := by simp [hb]
      refine ⟨flip a p,?_,shows_cons.mpr ⟨he,?_⟩⟩
      · intro q
        by_cases e : q=p
        · subst q;rw [he];exact h₀
        · rw [flip_other _ e]
          simpa [record,e] using ha q
      · simp only [step,he,flip_twice]
        exact hx
    · rintro ⟨a,ha,hx⟩
      obtain ⟨he,h⟩ := shows_cons.mp hx
      change a p=b at he
      refine ⟨he ▸ ha p,flip a p,?_,?_⟩
      · intro q
        by_cases e : q=p
        · simp [record,e,he]
        · simpa [record,e] using ha q
      · simpa only [step,he] using h

theorem box_iff : Allows (box R) a ↔ Local ⟨a,(0,0),.north⟩ R := by
  simp only [Allows,box,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    Local,Near,Int.sub_zero]
  constructor
  · intro h p hp
    exact (h p).resolve_left (by simp [hp])
  · intro h p
    by_cases hp : a p=true
    · exact .inr (h p hp)
    · exact .inl (Bool.eq_false_iff.mpr hp)

theorem feasible_iff : feasible R xs=true ↔ Realized R xs := by
  have he : Free (box R) := ⟨fun _ => false,fun _ => rfl⟩
  rw [feasible,check_iff he]
  constructor
  · rintro ⟨a,ha,hx⟩
    exact ⟨_,box_iff.mp ha,hx⟩
  · rintro ⟨s,hs,hx⟩
    obtain ⟨⟨a,p,d⟩,⟨hp,hd⟩,hu,he⟩ := hs.place blank
    change (0,0)=p at hp
    change Direction.north=d at hd
    subst p d
    exact ⟨a,box_iff.mpr hu,hx.transport (fun j _ => (he j).symm)⟩

#print axioms shows_cons
#print axioms check_iff
#print axioms box_iff
#print axioms feasible_iff
end LangtonsAnt.Oblique.Clock.Review

/-!
# One periodic continuation after the proposed first block

For a long enough observation a proposed period prescribes the
rest of the tape. Check only one sufficiently long finite piece.
An alternative negative completion exists exactly when the real
observation stopped before the last necessary local first visit.
-/
namespace LangtonsAnt.Oblique.Clock.Review

def fits (T P : Nat) (xs : List Bool) :=
  (List.range xs.length).all fun i => xs[i]? == some (delayed T P xs i)

def forecast (R T P : Nat) (xs : List Bool) :=
  (List.range (max xs.length (expense R T P))).map (delayed T P xs)

def possible (R T P : Nat) (xs : List Bool) :=
  fits T P xs && feasible R (forecast R T P xs)

variable {s t : State} {R T P K D : Nat} {xs : List Bool} {A : State → Prop}

theorem fits_iff : fits T P xs=true ↔
    ∀ i, i<xs.length → xs[i]?=some (delayed T P xs i) := by
  simp only [fits,List.all_eq_true,List.mem_range,beq_iff_eq]

theorem forecast_iff : Shows s (forecast R T P xs) ↔
    ∀ i, i<max xs.length (expense R T P) → delayed T P xs i=readColor s i := by
  simp only [Shows,forecast,List.length_map,List.length_range,List.getElem?_map]
  constructor
  · intro h i hi
    have he := h i hi
    rw [List.getElem?_range hi,Option.map_some] at he
    exact Option.some.inj he
  · intro h i hi
    rw [List.getElem?_range hi,Option.map_some,h i hi]

theorem possible_iff (hp : 0<P) (hn : T+P≤xs.length) :
    possible R T P xs=true ↔ Can R xs (Lag T P) := by
  rw [possible,Bool.and_eq_true,fits_iff,feasible_iff]
  constructor
  · rintro ⟨ha,s,hs,h⟩
    have he := forecast_iff.mp h
    refine ⟨s,hs,fun i hi => (ha i hi).trans (congrArg some (he i (by omega))),?_⟩
    have hc : Echo (run s T) P (length (laterRadius R T) P) := by
      intro i hi
      have shift (j : Nat) : readColor (run s T) j=readColor s (T+j) := by
        unfold readColor
        rw [run_add]
      rw [shift,shift,←he _ (by unfold expense;omega),←he _ (by unfold expense;omega)]
      unfold delayed
      rw [ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left,
        Nat.add_sub_cancel_left,Nat.add_mod_right]
    have hw := hc.force hp (hs.later T)
    refine ⟨offsetAt (run s T) P,?_⟩
    intro j hj
    obtain ⟨i,rfl⟩ := Nat.le.dest hj
    simpa only [←run_add,Nat.add_assoc] using hw i (Nat.zero_le _)
  · rintro ⟨s,hs,hx,v,hv⟩
    have he := delayed_eq (xs:=xs) hp hv (fun i hi => hx i (by omega))
    refine ⟨?_,s,hs,forecast_iff.mpr ?_⟩
    · rw [he];exact hx
    · rw [he];exact fun _ _ => rfl

/-- First flag: there is a positive completion. Second flag: there is
a negative completion. Neither flag means the input is impossible. -/
def Exact (R : Nat) (A : State → Prop) (xs : List Bool) (z : Bool × Bool) : Prop :=
  (z.1=true ↔ Can R xs A) ∧ (z.2=true ↔ Can R xs (fun s => ¬A s))

def unhit (R : Nat) (xs : List Bool) : Bool × Bool := (false,feasible R xs)
def hit (D : Nat) (xs : List Bool) : Bool × Bool := (true,decide (xs.length<D))

theorem unhit_iff (h : ¬Can R xs A) : Exact R A xs (unhit R xs) := by
  refine ⟨⟨by simp [unhit],fun e => (h e).elim⟩,?_⟩
  change feasible R xs=true ↔ _
  rw [feasible_iff]
  constructor
  · rintro ⟨s,hs,hx⟩
    exact ⟨s,hs,hx,fun g => h ⟨s,hs,hx,g⟩⟩
  · rintro ⟨s,hs,hx,_⟩
    exact ⟨s,hs,hx⟩

private theorem exclude (hx : Shows s xs) :
    (¬Can R xs (fun t => ¬A t)) ↔ ∀ t, Local t R → Same s t xs.length → A t := by
  constructor
  · intro h t ht he
    apply Classical.byContradiction
    intro hh
    exact h ⟨t,ht,hx.transport he,hh⟩
  · rintro h ⟨t,ht,he,hh⟩
    exact hh (h t ht (hx.same he))

theorem hit_iff (hs : Local s R) (hx : Shows s xs) (ha : A s)
    (hd : (∀ t, Local t R → Same s t xs.length → A t) ↔ D≤xs.length) :
    Exact R A xs (hit D xs) := by
  refine ⟨⟨fun _ => ⟨s,hs,hx,ha⟩,fun _ => rfl⟩,?_⟩
  change decide (xs.length<D)=true ↔ _
  rw [decide_eq_true_eq,←Nat.not_le,←hd,←exclude hx,Classical.not_not]

def full (R T P : Nat) (xs : List Bool) : Bool × Bool :=
  if possible R T P xs then hit (lateDeadline R T P xs) xs else unhit R xs

theorem full_iff (hp : 0<P) (hn : T+P≤xs.length) :
    Exact R (Lag T P) xs (full R T P xs) := by
  unfold full
  split
  next h =>
    obtain ⟨s,hs,hx,v,hv⟩ := (possible_iff hp hn).mp h
    exact hit_iff hs hx ⟨v,hv⟩
      (late_positive hp hv hs (fun i hi => hx i (by omega)) hn)
  next h => exact unhit_iff fun e => h ((possible_iff hp hn).mpr e)

def family (R T K : Nat) (xs : List Bool) : Bool × Bool :=
  match (List.range' 1 K).find? (fun P => possible R T P xs) with
  | none => unhit R xs
  | some P => hit (lateDeadline R T P xs) xs

theorem family_iff (hn : T+K+K≤xs.length) :
    Exact R (Within T K) xs (family R T K xs) := by
  unfold family
  cases he : (List.range' 1 K).find? (fun P => possible R T P xs) with
  | none =>
    apply unhit_iff
    rintro ⟨s,hs,hx,P,hp,hk,hg⟩
    have h := List.find?_range'_eq_none.mp he P hp (by omega)
    have hm := (possible_iff hp (by omega : T+P≤xs.length)).mpr ⟨s,hs,hx,hg⟩
    rw [hm] at h
    contradiction
  | some P =>
    rw [List.find?_range'_eq_some,List.mem_range'_1] at he
    obtain ⟨h,⟨hp,hk⟩,_⟩ := he
    obtain ⟨s,hs,hx,v,hv⟩ :=
      (possible_iff hp (by omega : T+P≤xs.length)).mp h
    exact hit_iff hs hx ⟨P,hp,by omega,v,hv⟩
      (family_positive hp (by omega : P≤K) hv hs (fun i hi => hx i (by omega)) (by omega))

#print axioms possible_iff
#print axioms unhit_iff
#print axioms hit_iff
#print axioms full_iff
#print axioms family_iff
end LangtonsAnt.Oblique.Clock.Review

/-!
# Shorter observations, including impossible prefixes

Split only on missing reads, never on full boards. Stop immediately
on an impossible branch. For the bounded family, once each proposed
period has seen one block, also stop on any branch no positive
continuation can realize.
-/
namespace LangtonsAnt.Oblique.Clock.Review
variable {s : State} {R T P K n N : Nat} {xs : List Bool} {b : Bool}
  {A : State → Prop} {g : List Bool → Bool × Bool} {live : List Bool → Bool}

def join (a b : Bool × Bool) : Bool × Bool :=
  (a.1 || b.1,a.2 || b.2)

def explore (R : Nat) (g : List Bool → Bool × Bool) (live : List Bool → Bool) :
    Nat → List Bool → Bool × Bool
  | 0,xs => g xs
  | k+1,xs =>
    if live xs then
      join (explore R g live k (xs++[false])) (explore R g live k (xs++[true]))
    else unhit R xs

def could (R T K : Nat) (xs : List Bool) : Bool :=
  feasible R xs && (List.range' 1 K).any fun P =>
    decide (xs.length<T+P) || possible R T P xs

def judge (R T P : Nat) (xs : List Bool) : Bool × Bool :=
  explore R (full R T P) (feasible R) (T+P-xs.length) xs

def rangeJudge (R T K : Nat) (xs : List Bool) : Bool × Bool :=
  explore R (family R T K) (could R T K) (T+K+K-xs.length) xs

theorem Shows.trim (h : Shows s (xs++[b])) : Shows s xs := by
  intro i hi
  have he := h i (by simp;omega)
  rwa [List.getElem?_append_left hi] at he

theorem Shows.grow (h : Shows s xs) : Shows s (xs++[readColor s xs.length]) := by
  intro i hi
  by_cases hl : i<xs.length
  · rw [List.getElem?_append_left hl]
    exact h i hl
  · simp only [List.length_append,List.length_cons,List.length_nil] at hi
    have he : i=xs.length := by omega
    subst i
    simp

theorem split_can (A : State → Prop) :
    Can R xs A ↔ Can R (xs++[false]) A ∨ Can R (xs++[true]) A := by
  constructor
  · rintro ⟨s,hs,hx,h⟩
    have he := hx.grow
    cases hb : readColor s xs.length <;> rw [hb] at he
    · exact .inl ⟨s,hs,he,h⟩
    · exact .inr ⟨s,hs,he,h⟩
  · rintro (⟨s,hs,hx,h⟩|⟨s,hs,hx,h⟩) <;> exact ⟨s,hs,hx.trim,h⟩

theorem could_of (h : Can R xs (Within T K)) : could R T K xs=true := by
  obtain ⟨s,hs,hx,P,hp,hk,hg⟩ := h
  rw [could,Bool.and_eq_true,feasible_iff,List.any_eq_true]
  refine ⟨⟨s,hs,hx⟩,P,List.mem_range'_1.mpr ⟨hp,by omega⟩,?_⟩
  rw [Bool.or_eq_true,decide_eq_true_eq]
  by_cases hn : T+P≤xs.length
  · exact .inr ((possible_iff hp hn).mpr ⟨s,hs,hx,hg⟩)
  · exact .inl (by omega)

theorem explore_iff (h : ∀ ys, N≤ys.length → Exact R A ys (g ys))
    (h₀ : ∀ ys, Can R ys A → live ys=true) (hn : N≤n+xs.length) :
    Exact R A xs (explore R g live n xs) := by
  induction n generalizing xs with
  | zero => exact h xs (by omega)
  | succ n ih =>
    rw [explore]
    split
    next =>
      have a := ih (xs:=xs++[false]) (by simp;omega)
      have b := ih (xs:=xs++[true]) (by simp;omega)
      constructor
      · simp only [join,Bool.or_eq_true,a.1,b.1,←split_can]
      · simp only [join,Bool.or_eq_true,a.2,b.2,←split_can]
    next e => exact unhit_iff fun h => e (h₀ xs h)

theorem judge_iff (hp : 0<P) : Exact R (Lag T P) xs (judge R T P xs) := by
  refine explore_iff (N:=T+P) (fun _ => full_iff hp) ?_ (by omega)
  rintro ys ⟨s,hs,hx,_⟩
  exact feasible_iff.mpr ⟨s,hs,hx⟩

theorem rangeJudge_iff : Exact R (Within T K) xs (rangeJudge R T K xs) :=
  explore_iff (N:=T+K+K) (fun _ => family_iff) (fun _ => could_of) (by omega)

#print axioms split_can
#print axioms could_of
#print axioms explore_iff
#print axioms judge_iff
#print axioms rangeJudge_iff
#eval judge 0 0 4 [true,true]
#eval judge 0 0 4 [false]
#eval judge 6 0 104 highwayWord
#eval rangeJudge 6 0 104 ((List.range 218).map certifiedColor)
end LangtonsAnt.Oblique.Clock.Review
