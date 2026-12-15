import SnowGate

/-!
# A two-unit reserve for one exceptional return

An old black read may lack a positive-time predecessor only on
the first positive return to the starting head. This can happen
at most once. We do not have to decide whether it ever happens.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Hail
open Ink Survey Late

def ExceptionAt (s : State) (n : Nat) : Prop :=
  readColor s n=true ∧ ¬First s n ∧ ¬Prior s n

def Future (s : State) (n : Nat) : Prop := ∃ j, n≤j ∧ ExceptionAt s j

noncomputable def hold (s : State) (n : Nat) : Nat := by
  classical
  exact if Future s n then 2 else 0

variable {s : State} {i j n : Nat} {xs : List Bool}

theorem ExceptionAt.initial (h : ExceptionAt s n) :
    0<n ∧ (run s n).pos=s.pos := by
  apply Classical.byContradiction
  intro hn
  apply h.2.1
  intro j hj he
  cases j with
  | zero => exact hn ⟨hj,he.symm⟩
  | succ k => exact h.2.2 ⟨k,hj,he⟩

theorem returned (hi : 0<i) (he : (run s i).pos=s.pos) : ¬Future s (i+1) := by
  rintro ⟨j,hj,h⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  exact h.2.2 ⟨k,hj,he.trans h.initial.2.symm⟩

theorem ExceptionAt.unique (h : ExceptionAt s i) (g : ExceptionAt s j) : i=j := by
  rcases Nat.lt_trichotomy i j with hl|he|hr
  · exact (returned h.initial.1 h.initial.2 ⟨j,hl,g⟩).elim
  · exact he
  · exact (returned g.initial.1 g.initial.2 ⟨i,hr,h⟩).elim

theorem spent (h : ¬Future s i) : hold s i=0 := by rw [hold,ite_eq_right h]

theorem reserve (h : Future s i) : hold s i=2 := by rw [hold,ite_eq_left h]

theorem budget (s : State) (i : Nat) : hold s i≤2 := by
  unfold hold
  split <;> omega

theorem monotone (s : State) (i : Nat) : hold s (i+1)≤hold s i := by
  by_cases h : Future s (i+1)
  · obtain ⟨j,hj,he⟩ := h
    rw [reserve (show Future s i from ⟨j,by omega,he⟩)]
    exact budget _ _
  · rw [spent h]
    exact Nat.zero_le _

theorem opening (h : Tail s n xs) (hl : xs.length=n) (hc : closes xs=true) :
    hold s (n+1)=0 := by
  obtain ⟨t,ht,hx⟩ := h
  have he : t=0 := by omega
  subst t
  change Review.Shows s xs at hx
  simp only [closes,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hc
  have hw : wordPos (bits xs) xs.length=wordPos (readColor s) xs.length := by
    apply congrArg Prod.fst
    apply wordTrace_congr
    intro j hj
    simp only [bits,hx j hj,Option.getD_some]
  have h₀ := (hc.2 0 hc.1).mpr rfl
  rw [hw,show wordPos (bits xs) 0=wordPos (readColor s) 0 from rfl,frame_eq,hl] at h₀
  exact spent (returned (by omega) h₀.symm)

#print axioms ExceptionAt.initial
#print axioms ExceptionAt.unique
#print axioms returned
#print axioms opening
end LangtonsAnt.Oblique.Clock.Snow.Hail

/-!
# Credit, opening rows and ordinary rows

Ordinary rows keep a reserve when an exceptional return is still
ahead. Opening rows use no reserve, and may only be used while the
row stores the whole prefix. On leaving these rows we must fund
the reserve unless the whole prefix gives a return to the head.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Hail
open Ink Survey Late

structure Card where
  past : List Bool
  tag : Nat
  credit : Nat
  prime : Bool
  hit : Nat
  ink : Nat
  dark : Nat
  old : Nat
  special : Nat
  cue : List Bool

def surcharge (x y : Card) :=
  if x.prime && !y.prime && !closes x.past then 2 else 0

def rebate (x : Card) (z : Bool) := if !x.prime && z then 2 else 0

noncomputable def extra (s : State) (i : Nat) (x : Card) :=
  if x.prime then 0 else hold s i

variable {s : State} {i n : Nat} {x y : Card} {z : Bool}

theorem saved (s : State) (i : Nat) (x : Card) : extra s i x≤hold s i := by
  unfold extra
  split <;> omega

theorem payment (h : Tail s i x.past) (hl : x.prime=true → x.past.length=i)
    (hz : z=true → ExceptionAt s i) (y : Card) :
    extra s (i+1) y + rebate x z ≤ extra s i x + surcharge x y := by
  have hn := saved s (i+1) y
  cases hx : x.prime with
  | false =>
    have he : extra s i x=hold s i := by simp [extra,hx]
    by_cases h' : z=true
    · have hm := hz h'
      have hs := spent (returned hm.initial.1 hm.initial.2)
      have hr := reserve (show Future s i from ⟨i,Nat.le_refl _,hm⟩)
      have hb : rebate x z=2 := by simp [rebate,hx,h']
      omega
    · have := monotone s i
      have hb : rebate x z=0 := by simp [rebate,Bool.eq_false_iff.mpr h']
      omega
  | true =>
    have hb : rebate x z=0 := by simp [rebate,hx]
    cases hy : y.prime with
    | true =>
      have : extra s (i+1) y=0 := by simp [extra,hy]
      omega
    | false =>
      cases hc : closes x.past with
      | true =>
        have hs := opening h (hl hx) hc
        omega
      | false =>
        have hpay : surcharge x y=2 := by simp [surcharge,hx,hy,hc]
        have := budget s (i+1)
        omega

#print axioms payment
end LangtonsAnt.Oblique.Clock.Snow.Hail

/-!
# A weighted discovery automaton

F is a first visit to white, B a first visit to black, L a
non-first black with positive predecessor, R a non-first white,
H an old black lacking that positive predecessor. All five
moves are checked whenever physically possible.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Hail
open Ink Survey Late

def number (x : Card) (c f z : Bool) :=
  if f then if c then x.ink else x.hit
  else if c then if z then x.special else x.dark
  else x.old

def tag (m : Nat) (c f z : Bool) :=
  if z then 0 else if f && c then 1 else mode m c f

def edgeOK (rows : List Card) (x : Card) (c f z : Bool) :=
  match rows[number x c f z]? with
  | none => false
  | some y => y.past.isSuffixOf (x.past++[c]) && decide
      (y.tag=tag x.tag c f z ∧
       (y.prime=true → x.prime=true ∧ y.past.length=x.past.length+1) ∧
       6*(if f && !c then 1 else 0)+y.credit+surcharge x y≤
         3+(if f then 1 else 0)+x.credit+rebate x z)

def checkOne (rows : List Card) (x : Card) (c f : Bool) :=
  edgeOK rows x c f false && decide (c=true → f=false → edgeOK rows x c f true=true)

def checkRow (rows : List Card) (x : Card) :=
  if x.cue=[] then
    checkOne rows x false false && checkOne rows x true false &&
      (decide (x.tag=4) || (checkOne rows x false true && checkOne rows x true true))
  else x.cue.isSuffixOf x.past && closes x.cue && checkOne rows x (!bits x.cue 0) false

def start (x : Card) (b : Bool) :=
  decide (x.past=[] ∧ x.tag=0 ∧ x.credit≤11 ∧ x.prime=b)

def cert (rows : List Card) :=
  rows.any (fun x => start x true) && rows.any (fun x => start x false) && rows.all (checkRow rows)

variable {s : State} {i : Nat} {x : Card} {rows : List Card}

theorem eligible (h : Tail s i x.past) (hm : Mark s i x.tag)
    (hg : checkRow rows x=true) :
    checkOne rows x (readColor s i) (Survey.fresh s i)=true := by
  unfold checkRow at hg
  split at hg
  · rw [Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq] at hg
    cases he : Survey.fresh s i with
    | true =>
      rcases hg.2 with hl|hl
      · rw [hl] at hm
        exact (hm.forbid (fresh_iff.mp he)).elim
      · cases readColor s i
        · exact hl.1
        · exact hl.2
    | false =>
      cases readColor s i
      · exact hg.1.1
      · exact hg.1.2
  · rw [Bool.and_eq_true,Bool.and_eq_true] at hg
    obtain ⟨he,hc⟩ := (h.keep hg.1.1).forced hg.1.2
    rw [he,hc]
    exact hg.2

theorem classify (hm : Mark s i x.tag)
    (hg : checkOne rows x (readColor s i) (Survey.fresh s i)=true) :
    ∃ z, edgeOK rows x (readColor s i) (Survey.fresh s i) z=true ∧
      (z=true → ExceptionAt s i) ∧
      Mark s (i+1) (tag x.tag (readColor s i) (Survey.fresh s i) z) := by
  rw [checkOne,Bool.and_eq_true,decide_eq_true_eq] at hg
  by_cases hf : First s i
  · refine ⟨false,hg.1,by simp,?_⟩
    rw [fresh_iff.mpr hf]
    cases hc : readColor s i with
    | false => exact hm.light hf hc
    | true => exact Mark.seen hf
  have h₀ : Survey.fresh s i=false := Bool.eq_false_iff.mpr (fun e => hf (fresh_iff.mp e))
  by_cases hc : readColor s i=true
  · by_cases hp : Prior s i
    · refine ⟨false,hg.1,by simp,?_⟩
      rw [h₀,hc]
      exact hm.black hp hc
    · exact ⟨true,hg.2 hc h₀,fun _ => ⟨hc,hf,hp⟩,Mark.clear _⟩
  · refine ⟨false,hg.1,by simp,?_⟩
    rw [h₀,Bool.eq_false_iff.mpr hc]
    exact Mark.clear _

#print axioms eligible
#print axioms classify
end LangtonsAnt.Oblique.Clock.Snow.Hail

/-!
# Charging white discoveries against both time and discoveries

Each fresh white incurs six units. Each query pays three units,
and a first visit (of either color) pays one more. This is the
form of the inequality which works additively on all intervals.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Hail
open Ink Survey Late

variable {s : State} {i T : Nat} {rows : List Card} {x : Card}

theorem onward (h : Tail s i x.past) (hm : Mark s i x.tag)
    (hl : x.prime=true → x.past.length=i)
    (hg : checkRow rows x=true) :
    ∃ y∈rows, Tail s (i+1) y.past ∧ Mark s (i+1) y.tag ∧
      (y.prime=true → y.past.length=i+1) ∧
      6*white s (i+1)+reach s i+y.credit+extra s (i+1) y ≤
      6*white s i+reach s (i+1)+3+x.credit+extra s i x := by
  obtain ⟨z,hu,hz,hh⟩ := classify hm (eligible h hm hg)
  simp only [edgeOK] at hu
  split at hu
  · contradiction
  next y hy =>
    rw [Bool.and_eq_true,decide_eq_true_eq] at hu
    refine ⟨y,List.mem_of_getElem? hy,h.extend.keep hu.1,?_,?_,?_⟩
    · rw [hu.2.1]
      exact hh
    · intro hp
      obtain ⟨ha,hb⟩ := hu.2.2.1 hp
      rw [hb,hl ha]
    · have hp := payment h hl hz y
      have hw := hu.2.2.2
      unfold reach
      rw [white_step,tick,advance,Bool.and_true]
      omega

theorem chain (hc : cert rows=true) (s : State) (T n : Nat) (b : Bool)
    (hb : b=true → T=0) :
    6*white s (T+n)+reach s T ≤
    6*white s T+reach s (T+n)+3*n+11+(if b then 0 else hold s T) := by
  simp only [cert,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,start,decide_eq_true_eq] at hc
  have aux (k : Nat) : ∃ x∈rows, Tail s (T+k) x.past ∧ Mark s (T+k) x.tag ∧
      (x.prime=true → x.past.length=T+k) ∧
      6*white s (T+k)+reach s T+x.credit+extra s (T+k) x ≤
      6*white s T+reach s (T+k)+3*k+11+(if b then 0 else hold s T) := by
    induction k with
    | zero =>
      have seed : ∃ x∈rows, x.past=[] ∧ x.tag=0 ∧ x.credit≤11 ∧ x.prime=b := by
        cases b
        · exact hc.1.2
        · exact hc.1.1
      obtain ⟨x,hx,he,hm,hp,hq⟩ := seed
      rw [Nat.add_zero]
      refine ⟨x,hx,?_,?_,?_,?_⟩
      · rw [he]
        exact ⟨T,rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
      · rw [hm];exact Mark.clear _
      · intro hl
        simp only [he,hb (hq.symm.trans hl),List.length_nil]
      · rw [extra,hq]
        omega
    | succ k ih =>
      obtain ⟨x,hx,he,hm,hl,hp⟩ := ih
      obtain ⟨y,hy,ha,hh,hb',hw⟩ := onward he hm hl (hc.2 x hx)
      rw [←Nat.add_assoc]
      exact ⟨y,hy,ha,hh,hb',by omega⟩
  obtain ⟨_,_,_,_,_,hw⟩ := aux n
  omega

#print axioms onward
#print axioms chain
end LangtonsAnt.Oblique.Clock.Snow.Hail

/-!
# The finite certificate and the resulting inequalities

The five opening rows have credits 11,9,7,5,3. The first four
open transitions are white discoveries; other transitions fund
the two-unit reserve. At the fifth row RRRR certifies the first
return to the head, so the exception can no longer be ahead.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Hail
open Ink Survey Late

private def R := false
private def L := true

set_option maxRecDepth 5000 in
def cards : List Card :=
  [⟨[], 0, 11, true, 2, 3, 1, 1, 1, []⟩,
   ⟨[], 0, 11, false, 4, 3, 1, 1, 1, []⟩,
   ⟨[R], 1, 9, true, 5, 3, 6, 7, 8, []⟩,
   ⟨[L], 1, 7, false, 9, 3, 6, 7, 1, []⟩,
   ⟨[R], 1, 9, false, 10, 3, 6, 1, 1, []⟩,
   ⟨[R,R], 1, 7, true, 11, 3, 6, 12, 8, []⟩,
   ⟨[L], 2, 7, false, 13, 3, 8, 7, 1, []⟩,
   ⟨[R], 0, 9, false, 10, 3, 1, 1, 1, []⟩,
   ⟨[L], 0, 7, false, 9, 3, 8, 7, 1, []⟩,
   ⟨[L,R], 1, 5, false, 14, 3, 6, 12, 8, []⟩,
   ⟨[R,R], 1, 7, false, 15, 3, 6, 7, 1, []⟩,
   ⟨[R,R,R], 1, 5, true, 16, 3, 17, 18, 19, []⟩,
   ⟨[R,R], 0, 7, false, 15, 3, 8, 7, 1, []⟩,
   ⟨[L,R], 3, 5, false, 20, 3, 6, 12, 8, []⟩,
   ⟨[L,R,R], 1, 3, false, 21, 3, 17, 18, 8, []⟩,
   ⟨[R,R,R], 1, 5, false, 22, 3, 6, 12, 8, []⟩,
   ⟨[R,R,R,R], 1, 3, true, 0, 0, 17, 0, 19, [R,R,R,R]⟩,
   ⟨[R,R,L], 2, 6, false, 23, 3, 8, 7, 1, []⟩,
   ⟨[R,R,R], 0, 5, false, 22, 3, 8, 12, 8, []⟩,
   ⟨[R,R,L], 0, 6, false, 24, 3, 8, 7, 1, []⟩,
   ⟨[L,R,R], 4, 3, false, 0, 0, 17, 18, 8, []⟩,
   ⟨[L,R,R,R], 1, 0, false, 0, 0, 0, 25, 0, [L,R,R,R]⟩,
   ⟨[R,R,R,R], 1, 3, false, 0, 0, 17, 0, 8, [R,R,R,R]⟩,
   ⟨[R,R,L,R], 3, 4, false, 26, 3, 6, 12, 8, []⟩,
   ⟨[R,R,L,R], 1, 4, false, 27, 3, 6, 12, 8, []⟩,
   ⟨[R,R,R,R], 0, 3, false, 0, 0, 19, 0, 8, [R,R,R,R]⟩,
   ⟨[R,R,L,R,R], 4, 2, false, 0, 0, 28, 18, 8, []⟩,
   ⟨[R,R,L,R,R], 1, 2, false, 21, 29, 28, 18, 8, []⟩,
   ⟨[R,R,L,R,R,L], 2, 5, false, 30, 3, 8, 31, 8, []⟩,
   ⟨[R,R,L], 1, 6, false, 24, 3, 6, 7, 1, []⟩,
   ⟨[R,R,L,R,R,L,R], 3, 3, false, 32, 3, 33, 34, 8, []⟩,
   ⟨[L,R], 0, 5, false, 14, 3, 8, 12, 8, []⟩,
   ⟨[R,R,L,R,R,L,R,R], 4, 1, false, 0, 0, 35, 36, 19, []⟩,
   ⟨[L,R,L], 2, 6, false, 37, 3, 8, 7, 1, []⟩,
   ⟨[L,R,R], 0, 3, false, 21, 3, 19, 18, 8, []⟩,
   ⟨[R,R,L,R,R,L,R,R,L], 2, 4, false, 38, 3, 8, 31, 8, []⟩,
   ⟨[L,R,R,R], 0, 0, false, 0, 0, 0, 25, 0, [L,R,R,R]⟩,
   ⟨[L,R,L,R], 3, 4, false, 39, 3, 6, 12, 8, []⟩,
   ⟨[R,R,L,R,R,L,R,R,L,R], 3, 2, false, 40, 41, 42, 34, 8, []⟩,
   ⟨[L,R,L,R,R], 4, 2, false, 0, 0, 43, 18, 8, []⟩,
   ⟨[R,R,L,R,R,L,R,R,L,R,R], 4, 0, false, 0, 0, 44, 36, 45, []⟩,
   ⟨[L,R,L], 1, 6, false, 46, 3, 6, 7, 1, []⟩,
   ⟨[L,R,R,L,R,R,L,R,L], 2, 5, false, 47, 3, 8, 31, 8, []⟩,
   ⟨[L,R,L,R,R,L], 2, 5, false, 48, 3, 8, 31, 8, []⟩,
   ⟨[R,R,L,R,R,L,R,R,L,R,R,L], 2, 3, false, 0, 0, 49, 0, 8, [R,R,L,R,R,L,R,R,L,R,R,L]⟩,
   ⟨[L,R,R,L,R,R,L,R,R,L], 0, 4, false, 50, 3, 8, 31, 8, []⟩,
   ⟨[L,R,L,R], 1, 4, false, 51, 3, 6, 12, 8, []⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R], 3, 3, false, 52, 3, 33, 34, 8, []⟩,
   ⟨[L,R,L,R,R,L,R], 3, 3, false, 53, 3, 33, 34, 8, []⟩,
   ⟨[L,L], 0, 6, false, 54, 3, 8, 7, 1, []⟩,
   ⟨[L,R,R,L,R,R,L,R,R,L,R], 1, 2, false, 55, 41, 42, 34, 8, []⟩,
   ⟨[L,R,L,R,R], 1, 2, false, 21, 29, 43, 18, 8, []⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R], 4, 1, false, 0, 0, 56, 36, 19, []⟩,
   ⟨[L,R,L,R,R,L,R,R], 4, 1, false, 0, 0, 57, 36, 19, []⟩,
   ⟨[L,L,R], 1, 4, false, 58, 3, 6, 12, 8, []⟩,
   ⟨[L,R,R,L,R,R,L,R,R,L,R,R], 1, 0, false, 0, 0, 0, 36, 0, [L,R,R,L,R,R,L,R,R,L,R,R]⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R,L], 2, 4, false, 59, 3, 8, 31, 8, []⟩,
   ⟨[L,R,L,R,R,L,R,R,L], 2, 4, false, 60, 3, 8, 31, 8, []⟩,
   ⟨[L,L,R,R], 1, 2, false, 21, 29, 61, 18, 8, []⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R,L,R], 3, 2, false, 62, 41, 63, 34, 8, []⟩,
   ⟨[L,R,L,R,R,L,R,R,L,R], 3, 2, false, 64, 41, 42, 34, 8, []⟩,
   ⟨[L,L,R,R,L], 2, 5, false, 65, 3, 8, 31, 8, []⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R,L,R,R], 4, 0, false, 0, 0, 66, 36, 67, []⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R,L,R,L], 2, 5, false, 68, 3, 8, 31, 8, []⟩,
   ⟨[L,R,L,R,R,L,R,R,L,R,R], 4, 0, false, 0, 0, 69, 36, 45, []⟩,
   ⟨[L,L,R,R,L,R], 3, 3, false, 70, 3, 33, 34, 8, []⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R,L,R,R,L], 2, 3, false, 71, 3, 49, 31, 8, []⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R,L,R,R,L], 0, 3, false, 72, 3, 49, 31, 8, []⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R,L,R,L,R], 3, 3, false, 73, 3, 33, 34, 8, []⟩,
   ⟨[L,R,L,R,R,L,R,R,L,R,R,L], 2, 0, false, 0, 0, 0, 74, 0, [L,R,L,R,R,L,R,R,L,R,R,L]⟩,
   ⟨[L,L,R,R,L,R,R], 4, 1, false, 0, 0, 75, 36, 19, []⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R,L,R,R,L,R], 3, 0, false, 0, 0, 0, 34, 0, [L,R,R,L,R,R,L,R,L,R,R,L,R,R,L,R]⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R,L,R,R,L,R], 1, 0, false, 0, 0, 0, 34, 0, [L,R,R,L,R,R,L,R,L,R,R,L,R,R,L,R]⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R,L,R,L,R,R], 4, 1, false, 0, 0, 76, 36, 19, []⟩,
   ⟨[L,R,R,L,R,R,L,R,R,L,R], 0, 3, false, 55, 3, 77, 34, 8, []⟩,
   ⟨[L,L,R,R,L,R,R,L], 2, 4, false, 78, 3, 8, 31, 8, []⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R,L,R,L,R,R,L], 2, 4, false, 79, 3, 8, 31, 8, []⟩,
   ⟨[L,R,L], 0, 6, false, 46, 3, 8, 7, 1, []⟩,
   ⟨[L,L,R,R,L,R,R,L,R], 3, 2, false, 80, 41, 42, 34, 8, []⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R,L,R,L,R,R,L,R], 3, 2, false, 81, 41, 82, 34, 8, []⟩,
   ⟨[L,L,R,R,L,R,R,L,R,R], 4, 0, false, 0, 0, 83, 36, 45, []⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,R], 4, 0, false, 0, 0, 84, 36, 85, []⟩,
   ⟨[L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,L], 2, 5, false, 86, 3, 8, 31, 8, []⟩,
   ⟨[L,L,R,R,L,R,R,L,R,R,L], 2, 3, false, 87, 3, 49, 31, 8, []⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,R,L], 2, 1, false, 0, 0, 0, 88, 0, [L,R,R,L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,R,L]⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,R,L], 0, 1, false, 0, 0, 0, 88, 0, [L,R,R,L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,R,L]⟩,
   ⟨[L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,L,R], 3, 3, false, 89, 3, 33, 34, 8, []⟩,
   ⟨[L,L,R,R,L,R,R,L,R,R,L,R], 3, 0, false, 0, 0, 0, 34, 0, [L,L,R,R,L,R,R,L,R,R,L,R]⟩,
   ⟨[R,R,L,R], 0, 4, false, 27, 3, 8, 12, 8, []⟩,
   ⟨[L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,L,R,R], 4, 0, false, 0, 0, 90, 36, 91, []⟩,
   ⟨[L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,L,R,R,L], 2, 3, false, 92, 3, 49, 31, 8, []⟩,
   ⟨[L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,L,R,R,L], 0, 3, false, 93, 3, 49, 31, 8, []⟩,
   ⟨[L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,L,R,R,L,R], 3, 0, false, 0, 0, 0, 34, 0, [L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,L,R,R,L,R]⟩,
   ⟨[L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,L,R,R,L,R], 1, 0, false, 0, 0, 0, 34, 0, [L,R,R,L,R,L,R,R,L,R,L,R,R,L,R,L,R,R,L,R]⟩]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 5000 in
theorem verified : cert cards=true := by decide +kernel

variable {s : State} {T B : Nat} {ps : List Point}

theorem direct (s : State) (n : Nat) : 6*white s n≤3*n+reach s n+11 := by
  have h := chain verified s 0 n true (fun _ => rfl)
  rw [Nat.zero_add,show reach s 0=0 from rfl,show white s 0=0 from rfl] at h
  change 6*white s n+0 ≤ 6*0+reach s n+3*n+11+0 at h
  omega

theorem finite (hc : ∀ p, s.board p=true → p∈ps) (n : Nat) :
    5*reach s n≤3*n+6*ps.length+11 := by
  have ha := charge hc n
  have hw := direct s n
  omega

theorem weighted (s : State) (T n : Nat) :
    6*white s (T+n)+reach s T ≤ 6*white s T+reach s (T+n)+3*n+11+hold s T := by
  have h := chain verified s T n false (by simp)
  exact h

theorem all_windows (s : State) (T n : Nat) :
    6*white s (T+n)+reach s T ≤ 6*white s T+reach s (T+n)+3*n+13 := by
  have h := weighted s T n
  have := budget s T
  omega

theorem later (h : ∀ i, T≤i → Safe s i) (n : Nat) :
    5*(reach s (T+n)-reach s T)≤3*n+11 := by
  have ht : ¬ Future s T := by
    rintro ⟨i,hi,hh⟩
    exact hh.2.2 (h i hi hh.1)
  have hw := weighted s T n
  rw [spent ht] at hw
  have he (k : Nat) : reach s (T+k)+white s T=white s (T+k)+reach s T := by
    induction k with
    | zero => rw [Nat.add_zero,Nat.add_comm]
    | succ k ih =>
      unfold reach at ih ⊢
      rw [←Nat.add_assoc,white_step,tick,advance,Bool.and_true]
      cases hf : Survey.fresh s (T+k) with
      | true =>
        rw [(h _ (by omega : T≤T+k)).white (fresh_iff.mp hf)]
        simp only [Bool.not_false,Bool.true_and,ite_true]
        omega
      | false =>
        simp only [Bool.false_and,Bool.false_eq_true,ite_false,Nat.add_zero]
        exact ih
  have := he n
  omega

theorem eventual (hf : FiniteSupport s.board) :
    ∃ M, ∀ T, M≤T → ∀ n, 5*(reach s (T+n)-reach s T)≤3*n+11 := by
  obtain ⟨M,hm⟩ := Late.cutoff hf
  exact ⟨M,fun _ ht => later (fun i hi => hm i (by omega))⟩

#print axioms verified
#print axioms direct
#print axioms finite
#print axioms weighted
#print axioms all_windows
#print axioms later
#print axioms eventual
end LangtonsAnt.Oblique.Clock.Snow.Hail
