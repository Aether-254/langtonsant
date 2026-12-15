import SnowCheck

/-!
# A finite-support constraint not present on arbitrary white income

Any late black reading is at a site with an earlier visit at
positive time. A first visit to an initial black mark is a finite
exception. The first positive return to the initial head, if it
occurs, is a separate possible exception: there is no predecessor
edge at time zero.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Late
open Ink Survey

def Prior (s : State) (n : Nat) : Prop :=
  ∃ t, t+1<n ∧ (run s (t+1)).pos=(run s n).pos

def Safe (s : State) (n : Nat) : Prop :=
  readColor s n=true → Prior s n

variable {s : State} {t i j n : Nat}

theorem prior_not_first (h : Prior s n) : ¬First s n := by
  obtain ⟨t,ht,he⟩ := h
  exact fun hf => hf _ ht he

theorem Safe.white (h : Safe s n) (hf : First s n) : readColor s n=false :=
  Bool.eq_false_iff.mpr fun e => prior_not_first (h e) hf

theorem head (s : State) : ∃ H, ∀ i, H≤i → (run s i).pos=s.pos → Prior s i := by
  by_cases h : ∃ t, (run s (t+1)).pos=s.pos
  · obtain ⟨t,he⟩ := h
    exact ⟨t+2,fun i hi e => ⟨t,by omega,he.trans e.symm⟩⟩
  · refine ⟨1,?_⟩
    intro i hi he
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
    exact (h ⟨k,he⟩).elim

theorem cutoff (hf : FiniteSupport s.board) : ∃ M, ∀ i, M≤i → Safe s i := by
  obtain ⟨ps,hc⟩ := hf
  obtain ⟨B,hb⟩ := away s ps
  obtain ⟨H,hh⟩ := head s
  refine ⟨max B H,?_⟩
  intro i hi he
  apply Classical.byContradiction
  intro hn
  have first : First s i := by
    intro j hj hp
    cases j with
    | zero => exact hn (hh i (by omega) hp.symm)
    | succ t => exact hn ⟨t,hj,hp⟩
  exact hb i (by omega) first (hc _ (first.ink.symm.trans he))

#print axioms head
#print axioms cutoff
end LangtonsAnt.Oblique.Clock.Snow.Late

/-!
# The opposite-neighbor obstruction

Suppose the ant arrives from a new cell, reads black, and then
turns right twice. The ensuing site lies directly ahead of the
arrival heading. Any earlier positive-time visit to the black
site used an edge on this same axis. Therefore at least one of
the two opposite neighbors cannot be new.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Late
open Ink Survey

variable {s : State} {i j n : Nat}

private theorem separated (h : i<j) (he : (run s i).pos=(run s j).pos) : i+2<j := by
  have one (p : Point) (d : Direction) : p≠move p d := by
    cases p
    cases d <;> simp [move] <;> omega
  have two (p : Point) (d : Direction) (c : Bool) :
      p≠move (move p d) (turn c d) := by
    cases p
    cases c <;> cases d <;> simp [move,turn,Direction.right,Direction.left] <;> omega
  by_cases h₁ : j=i+1
  · subst j
    exact (one (run s i).pos (run s (i+1)).dir he).elim
  by_cases h₂ : j=i+2
  · subst j
    exact (two (run s i).pos (run s (i+1)).dir (readColor s (i+1)) he).elim
  omega

set_option maxHeartbeats 2400000 in
private theorem crossed {a b p : Point} {d e : Direction} (c : Bool)
    (ha : move a d=p) (hb : move b e=p) :
    a=b ∨ a=move p e ∨ move p (turn c d)=b ∨ move p (turn c d)=move p e := by
  cases a
  cases b
  cases p
  cases c <;> cases d <;> cases e <;>
    simp [move,turn,Direction.left,Direction.right] at ha hb ⊢ <;> omega

private theorem forward (h₁ : readColor s (i+1)=true) (h₂ : readColor s (i+2)=false)
    (h₃ : readColor s (i+3)=false) :
    (run s (i+4)).pos=move (run s (i+1)).pos (run s (i+1)).dir := by
  have path (p : Point) (d : Direction) :
      move (move (move p (turn true d)) (turn false (turn true d)))
        (turn false (turn false (turn true d)))=move p d := by
    cases p
    cases d <;> simp [move,turn,Direction.right,Direction.left] <;> omega
  have pos (n : Nat) : (run s (n+1)).pos=
      move (run s n).pos (turn (readColor s n) (run s n).dir) := rfl
  have dir (n : Nat) : (run s (n+1)).dir=turn (readColor s n) (run s n).dir := rfl
  rw [pos (i+3),pos (i+2),pos (i+1),dir (i+2),dir (i+1),h₁,h₂,h₃,path]

theorem blocked (hf : First s i) (hp : Prior s (i+1)) (h₁ : readColor s (i+1)=true)
    (h₂ : readColor s (i+2)=false) (h₃ : readColor s (i+3)=false) :
    ¬First s (i+4) := by
  rintro hn
  obtain ⟨t,ht,he⟩ := hp
  have gap := separated ht he
  have ha : move (run s t).pos (run s (t+1)).dir=(run s (i+1)).pos := he
  have hb : move (run s i).pos (run s (i+1)).dir=(run s (i+1)).pos := rfl
  have hh := crossed (readColor s (t+1)) ha hb
  have hu : (run s (t+2)).pos=move (run s (i+1)).pos
      (turn (readColor s (t+1)) (run s (t+1)).dir) := by rw [←he];rfl
  rw [←forward h₁ h₂ h₃,←hu] at hh
  rcases hh with h|h|h|h
  · exact hf t (by omega) h
  · exact hn t (by omega) h
  · exact hf (t+2) (by omega) h
  · exact hn (t+2) (by omega) h

#print axioms blocked
end LangtonsAnt.Oblique.Clock.Snow.Late

/-!
# A four-event marker

The marker tracks a suffix of the discovery pattern F,L,F,F.
Here F stands for a first query (necessarily white while safe)
and L for a black query. Once the whole suffix has been seen,
the next site cannot be a discovery.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Late
open Survey Ink

inductive Mark (s : State) : Nat → Nat → Prop where
  | clear (n) : Mark s n 0
  | seen {i} (a : First s i) : Mark s (i+1) 1
  | dark {i} (a : First s i) (b : Prior s (i+1)) (c : readColor s (i+1)=true) :
      Mark s (i+2) 2
  | turn {i} (a : First s i) (b : Prior s (i+1)) (c : readColor s (i+1)=true)
      (d : First s (i+2)) (e : readColor s (i+2)=false) : Mark s (i+3) 3
  | close {i} (a : First s i) (b : Prior s (i+1)) (c : readColor s (i+1)=true)
      (d : readColor s (i+2)=false) (e : First s (i+3)) (f : readColor s (i+3)=false) :
      Mark s (i+4) 4

def mode (m : Nat) (c f : Bool) : Nat :=
  if f then if m=2 then 3 else if m=3 then 4 else 1
  else if c then if m=1 ∨ m=3 ∨ m=4 then 2 else 0
  else 0

variable {s : State} {i n m : Nat}

theorem Mark.forbid (h : Mark s n 4) : ¬First s n := by
  cases h with
  | close a b c d _ f => exact blocked a b c d f

theorem Mark.light (h : Mark s n m) (a : First s n) (b : readColor s n=false) :
    Mark s (n+1) (mode m false true) := by
  cases h with
  | clear => exact Mark.seen a
  | seen => exact Mark.seen a
  | dark c d e => exact Mark.turn c d e a b
  | turn c d e _ f => exact Mark.close c d e f a b
  | close => exact Mark.seen a

theorem Mark.black (h : Mark s n m) (a : Prior s n) (b : readColor s n=true) :
    Mark s (n+1) (mode m true false) := by
  cases h with
  | clear => exact Mark.clear _
  | seen c => exact Mark.dark c a b
  | dark => exact Mark.clear _
  | turn _ _ _ c _ => exact Mark.dark c a b
  | close _ _ _ _ c _ => exact Mark.dark c a b

theorem Mark.step (h : Mark s n m) (hs : Safe s n) :
    Mark s (n+1) (mode m (readColor s n) (Survey.fresh s n)) := by
  cases he : Survey.fresh s n with
  | true =>
    have hr := hs.white (fresh_iff.mp he)
    rw [hr]
    exact h.light (fresh_iff.mp he) hr
  | false =>
    cases hc : readColor s n with
    | true => exact h.black (hs hc) hc
    | false => exact Mark.clear _

#print axioms Mark.forbid
#print axioms Mark.step
end LangtonsAnt.Oblique.Clock.Snow.Late

/-!
# Certifying a later, stronger discovery clock

Rows track both a read suffix and a marker. When there is no
return cue we must check all three physically possible labels
(old white, old black, new white), unless the marker excludes the
new label. All costs are checked at denominator five.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Late
open Survey Ink

structure Node where
  past : List Bool
  tag : Nat
  balance : Nat
  hit : Nat
  dark : Nat
  old : Nat
  cue : List Bool

def jump (rows : List Node) (x : Node) (c f : Bool) :=
  let i := if f then x.hit else if c then x.dark else x.old
  match rows[i]? with
  | none => false
  | some y => y.past.isSuffixOf (x.past++[c]) &&
      decide (y.tag=mode x.tag c f ∧ 5*(if f then 1 else 0)+y.balance≤3+x.balance)

def good (rows : List Node) (x : Node) :=
  if x.cue=[] then
    jump rows x false false && jump rows x true false &&
      (decide (x.tag=4) || jump rows x false true)
  else x.cue.isSuffixOf x.past && closes x.cue && jump rows x (!bits x.cue 0) false

def valid (rows : List Node) :=
  rows.any (fun x => decide (x.past=[] ∧ x.tag=0 ∧ x.balance≤14)) && rows.all (good rows)

variable {s : State} {i n T : Nat} {rows : List Node} {x : Node}

theorem enabled (hs : Safe s i) (h : Tail s i x.past) (hm : Mark s i x.tag)
    (hg : good rows x=true) : jump rows x (readColor s i) (Survey.fresh s i)=true := by
  unfold good at hg
  split at hg
  · rw [Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hg
    cases he : Survey.fresh s i with
    | true =>
      rw [hs.white (fresh_iff.mp he)]
      rcases hg.2 with hl|hl
      · rw [hl] at hm
        exact (hm.forbid (fresh_iff.mp he)).elim
      · exact hl
    | false =>
      cases hc : readColor s i with
      | false => exact hg.1.1
      | true => exact hg.1.2
  · rw [Bool.and_eq_true,Bool.and_eq_true] at hg
    obtain ⟨he,hc⟩ := (h.keep hg.1.1).forced hg.1.2
    rw [he,hc]
    exact hg.2

theorem transit (hs : Safe s i) (h : Tail s i x.past) (hm : Mark s i x.tag)
    (hg : good rows x=true) :
    ∃ y∈rows, Tail s (i+1) y.past ∧ Mark s (i+1) y.tag ∧
      5*reach s (i+1)+y.balance≤5*reach s i+3+x.balance := by
  have hu := enabled hs h hm hg
  simp only [jump] at hu
  split at hu
  · contradiction
  next y hy =>
    rw [Bool.and_eq_true,decide_eq_true_eq] at hu
    refine ⟨y,List.mem_of_getElem? hy,h.extend.keep hu.1,?_,?_⟩
    · rw [hu.2.1]
      exact hm.step hs
    · unfold reach
      rw [advance,Bool.and_true]
      have := hu.2.2
      omega

theorem account (hc : valid rows=true) (h : ∀ i, T≤i → Safe s i) (n : Nat) :
    ∃ x∈rows, Tail s (T+n) x.past ∧ Mark s (T+n) x.tag ∧
      5*reach s (T+n)+x.balance≤5*reach s T+3*n+14 := by
  simp only [valid,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,decide_eq_true_eq] at hc
  induction n with
  | zero =>
    obtain ⟨x,hx,he,hm,hb⟩ := hc.1
    rw [Nat.add_zero]
    refine ⟨x,hx,?_,?_,by omega⟩
    · rw [he]
      exact ⟨T,rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    · rw [hm];exact Mark.clear _
  | succ n ih =>
    obtain ⟨x,hx,he,hm,hb⟩ := ih
    obtain ⟨y,hy,ht,hh,hw⟩ := transit (h (T+n) (by omega)) he hm (hc.2 x hx)
    rw [←Nat.add_assoc]
    exact ⟨y,hy,ht,hh,by omega⟩

#print axioms enabled
#print axioms transit
#print axioms account
end LangtonsAnt.Oblique.Clock.Snow.Late

/-!
A finite certificate for the stronger late-window inequality.
This statement does not claim that the limiting slope is attained.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Late
open Survey Growth

private def R := false
private def L := true

set_option maxRecDepth 5000 in
def atlas : List Node :=
  [⟨[], 0, 14, 1, 2, 3, []⟩,
   ⟨[R], 1, 12, 4, 5, 6, []⟩,
   ⟨[L], 0, 9, 7, 8, 9, []⟩,
   ⟨[R], 0, 12, 4, 10, 6, []⟩,
   ⟨[R,R], 1, 10, 11, 5, 12, []⟩,
   ⟨[R,L], 2, 9, 13, 14, 9, []⟩,
   ⟨[R,R], 0, 10, 11, 10, 12, []⟩,
   ⟨[L,R], 1, 7, 15, 16, 17, []⟩,
   ⟨[L,L], 0, 9, 18, 8, 19, []⟩,
   ⟨[L,R], 0, 7, 15, 20, 17, []⟩,
   ⟨[R,L], 0, 9, 7, 14, 9, []⟩,
   ⟨[R,R,R], 1, 8, 21, 5, 22, []⟩,
   ⟨[R,R,R], 0, 8, 21, 10, 22, []⟩,
   ⟨[L,R], 3, 7, 23, 16, 17, []⟩,
   ⟨[R,L,L], 0, 7, 24, 8, 25, []⟩,
   ⟨[L,R,R], 1, 5, 26, 27, 28, []⟩,
   ⟨[L,R,L], 2, 7, 29, 14, 30, []⟩,
   ⟨[L,R,R], 0, 6, 26, 31, 28, []⟩,
   ⟨[L,L,R], 1, 7, 32, 16, 33, []⟩,
   ⟨[L,L,R], 0, 7, 32, 20, 33, []⟩,
   ⟨[L,R,L], 0, 9, 34, 14, 30, []⟩,
   ⟨[R,R,R,R], 1, 6, 0, 5, 0, [R,R,R,R]⟩,
   ⟨[R,R,R,R], 0, 6, 0, 10, 0, [R,R,R,R]⟩,
   ⟨[L,R,R], 4, 5, 0, 27, 28, []⟩,
   ⟨[R,L,L,R], 1, 5, 35, 16, 36, []⟩,
   ⟨[R,L,L,R], 0, 6, 35, 20, 36, []⟩,
   ⟨[L,R,R,R], 1, 3, 0, 0, 22, [L,R,R,R]⟩,
   ⟨[L,R,R,L], 2, 8, 37, 14, 38, []⟩,
   ⟨[L,R,R,R], 0, 3, 0, 0, 22, [L,R,R,R]⟩,
   ⟨[L,R,L,R], 3, 5, 39, 16, 40, []⟩,
   ⟨[L,R,L,R], 0, 7, 41, 20, 40, []⟩,
   ⟨[L,R,R,L], 0, 9, 42, 14, 38, []⟩,
   ⟨[L,L,R,R], 1, 5, 26, 43, 28, []⟩,
   ⟨[L,L,R,R], 0, 6, 26, 44, 28, []⟩,
   ⟨[L,R,L,R], 1, 7, 41, 16, 40, []⟩,
   ⟨[R,L,L,R,R], 1, 3, 45, 43, 46, []⟩,
   ⟨[R,L,L,R,R], 0, 6, 45, 44, 46, []⟩,
   ⟨[L,R,R,L,R], 3, 6, 47, 16, 48, []⟩,
   ⟨[L,R,R,L,R], 0, 7, 49, 20, 48, []⟩,
   ⟨[L,R,L,R,R], 4, 3, 0, 50, 28, []⟩,
   ⟨[L,R,L,R,R], 0, 6, 26, 51, 28, []⟩,
   ⟨[L,R,L,R,R], 1, 5, 26, 50, 28, []⟩,
   ⟨[L,R,R,L,R], 1, 7, 49, 16, 48, []⟩,
   ⟨[L,L,R,R,L], 2, 6, 52, 14, 53, []⟩,
   ⟨[L,L,R,R,L], 0, 9, 54, 14, 53, []⟩,
   ⟨[R,L,L,R,R,R], 1, 0, 0, 0, 55, [L,R,R,R]⟩,
   ⟨[R,L,L,R,R,R], 0, 0, 0, 0, 55, [L,R,R,R]⟩,
   ⟨[L,R,R,L,R,R], 4, 4, 0, 56, 28, []⟩,
   ⟨[L,R,R,L,R,R], 0, 6, 26, 57, 28, []⟩,
   ⟨[L,R,R,L,R,R], 1, 5, 26, 56, 28, []⟩,
   ⟨[L,R,L,R,R,L], 2, 6, 58, 14, 59, []⟩,
   ⟨[L,R,L,R,R,L], 0, 9, 60, 14, 59, []⟩,
   ⟨[L,L,R,R,L,R], 3, 4, 61, 16, 62, []⟩,
   ⟨[L,L,R,R,L,R], 0, 7, 63, 20, 62, []⟩,
   ⟨[L,L,R,R,L,R], 1, 7, 63, 16, 62, []⟩,
   ⟨[R,L,L,R,R,R,R], 0, 1, 0, 64, 0, [R,R,R,R]⟩,
   ⟨[L,R,R,L,R,R,L], 2, 7, 65, 14, 66, []⟩,
   ⟨[L,R,R,L,R,R,L], 0, 9, 67, 14, 66, []⟩,
   ⟨[L,R,L,R,R,L,R], 3, 4, 68, 69, 70, []⟩,
   ⟨[L,R,L,R,R,L,R], 0, 7, 71, 72, 70, []⟩,
   ⟨[L,R,L,R,R,L,R], 1, 7, 71, 69, 70, []⟩,
   ⟨[L,L,R,R,L,R,R], 4, 2, 0, 73, 28, []⟩,
   ⟨[L,L,R,R,L,R,R], 0, 6, 26, 74, 28, []⟩,
   ⟨[L,L,R,R,L,R,R], 1, 5, 26, 73, 28, []⟩,
   ⟨[R,L,L,R,R,R,R,L], 0, 4, 0, 14, 0, [R,L,L,R,R,R,R,L]⟩,
   ⟨[L,R,R,L,R,R,L,R], 3, 5, 75, 16, 76, []⟩,
   ⟨[L,R,R,L,R,R,L,R], 0, 7, 77, 20, 76, []⟩,
   ⟨[L,R,R,L,R,R,L,R], 1, 7, 77, 16, 76, []⟩,
   ⟨[L,R,L,R,R,L,R,R], 4, 2, 0, 78, 28, []⟩,
   ⟨[L,R,L,R,R,L,R,L], 2, 6, 79, 14, 80, []⟩,
   ⟨[L,R,L,R,R,L,R,R], 0, 6, 26, 81, 28, []⟩,
   ⟨[L,R,L,R,R,L,R,R], 1, 5, 26, 78, 28, []⟩,
   ⟨[L,R,L,R,R,L,R,L], 0, 9, 82, 14, 80, []⟩,
   ⟨[L,L,R,R,L,R,R,L], 2, 5, 83, 14, 84, []⟩,
   ⟨[L,L,R,R,L,R,R,L], 0, 9, 85, 14, 84, []⟩,
   ⟨[L,R,R,L,R,R,L,R,R], 4, 3, 0, 86, 28, []⟩,
   ⟨[L,R,R,L,R,R,L,R,R], 0, 5, 26, 87, 28, []⟩,
   ⟨[L,R,R,L,R,R,L,R,R], 1, 5, 26, 86, 28, []⟩,
   ⟨[L,R,L,R,R,L,R,R,L], 2, 5, 88, 14, 89, []⟩,
   ⟨[L,R,L,R,R,L,R,L,R], 3, 4, 90, 16, 91, []⟩,
   ⟨[L,R,L,R,R,L,R,L,R], 0, 7, 92, 20, 91, []⟩,
   ⟨[L,R,L,R,R,L,R,R,L], 0, 9, 93, 14, 89, []⟩,
   ⟨[L,R,L,R,R,L,R,L,R], 1, 7, 92, 16, 91, []⟩,
   ⟨[L,L,R,R,L,R,R,L,R], 3, 3, 94, 95, 96, []⟩,
   ⟨[L,L,R,R,L,R,R,L,R], 0, 7, 97, 98, 96, []⟩,
   ⟨[L,L,R,R,L,R,R,L,R], 1, 7, 97, 95, 96, []⟩,
   ⟨[L,R,R,L,R,R,L,R,R,L], 2, 6, 99, 14, 100, []⟩,
   ⟨[L,R,R,L,R,R,L,R,R,L], 0, 6, 101, 14, 100, []⟩,
   ⟨[L,R,L,R,R,L,R,R,L,R], 3, 3, 102, 103, 104, []⟩,
   ⟨[L,R,L,R,R,L,R,R,L,R], 0, 7, 105, 106, 104, []⟩,
   ⟨[L,R,L,R,R,L,R,L,R,R], 4, 2, 0, 107, 28, []⟩,
   ⟨[L,R,L,R,R,L,R,L,R,R], 0, 6, 26, 108, 28, []⟩,
   ⟨[L,R,L,R,R,L,R,L,R,R], 1, 5, 26, 107, 28, []⟩,
   ⟨[L,R,L,R,R,L,R,R,L,R], 1, 7, 105, 103, 104, []⟩,
   ⟨[L,L,R,R,L,R,R,L,R,R], 4, 1, 0, 109, 28, []⟩,
   ⟨[L,L,R,R,L,R,R,L,R,L], 2, 6, 110, 14, 111, []⟩,
   ⟨[L,L,R,R,L,R,R,L,R,R], 0, 5, 26, 112, 28, []⟩,
   ⟨[L,L,R,R,L,R,R,L,R,R], 1, 5, 26, 109, 28, []⟩,
   ⟨[L,L,R,R,L,R,R,L,R,L], 0, 9, 113, 14, 111, []⟩,
   ⟨[L,R,R,L,R,R,L,R,R,L,R], 3, 4, 114, 16, 115, []⟩,
   ⟨[L,R,R,L,R,R,L,R,R,L,R], 0, 6, 116, 20, 115, []⟩,
   ⟨[L,R,R,L,R,R,L,R,R,L,R], 1, 4, 116, 16, 115, []⟩,
   ⟨[L,R,L,R,R,L,R,R,L,R,R], 4, 0, 0, 117, 28, []⟩,
   ⟨[L,R,L,R,R,L,R,R,L,R,L], 2, 6, 118, 14, 119, []⟩,
   ⟨[L,R,L,R,R,L,R,R,L,R,R], 0, 5, 26, 120, 28, []⟩,
   ⟨[L,R,L,R,R,L,R,R,L,R,R], 1, 5, 26, 117, 28, []⟩,
   ⟨[L,R,L,R,R,L,R,R,L,R,L], 0, 9, 121, 14, 119, []⟩,
   ⟨[L,R,L,R,R,L,R,L,R,R,L], 2, 5, 122, 14, 123, []⟩,
   ⟨[L,R,L,R,R,L,R,L,R,R,L], 0, 9, 124, 14, 123, []⟩,
   ⟨[L,L,R,R,L,R,R,L,R,R,L], 2, 4, 125, 14, 126, []⟩,
   ⟨[L,L,R,R,L,R,R,L,R,L,R], 3, 4, 127, 16, 128, []⟩,
   ⟨[L,L,R,R,L,R,R,L,R,L,R], 0, 7, 129, 20, 128, []⟩,
   ⟨[L,L,R,R,L,R,R,L,R,R,L], 0, 4, 130, 14, 126, []⟩,
   ⟨[L,L,R,R,L,R,R,L,R,L,R], 1, 7, 129, 16, 128, []⟩,
   ⟨[L,R,R,L,R,R,L,R,R,L,R,R], 4, 0, 0, 0, 28, [L,R,R,L,R,R,L,R,R,L,R,R]⟩,
   ⟨[L,R,R,L,R,R,L,R,R,L,R,R], 0, 0, 0, 0, 28, [L,R,R,L,R,R,L,R,R,L,R,R]⟩,
   ⟨[L,R,R,L,R,R,L,R,R,L,R,R], 1, 0, 0, 0, 28, [L,R,R,L,R,R,L,R,R,L,R,R]⟩,
   ⟨[L,R,L,R,R,L,R,R,L,R,R,L], 2, 3, 0, 0, 100, [L,R,L,R,R,L,R,R,L,R,R,L]⟩,
   ⟨[L,R,L,R,R,L,R,R,L,R,L,R], 3, 4, 131, 16, 132, []⟩,
   ⟨[L,R,L,R,R,L,R,R,L,R,L,R], 0, 7, 133, 20, 132, []⟩,
   ⟨[L,R,L,R,R,L,R,R,L,R,R,L], 0, 3, 0, 0, 100, [L,R,L,R,R,L,R,R,L,R,R,L]⟩,
   ⟨[L,R,L,R,R,L,R,R,L,R,L,R], 1, 7, 133, 16, 132, []⟩,
   ⟨[L,R,L,R,R,L,R,L,R,R,L,R], 3, 3, 134, 69, 135, []⟩,
   ⟨[L,R,L,R,R,L,R,L,R,R,L,R], 0, 7, 136, 72, 135, []⟩,
   ⟨[L,R,L,R,R,L,R,L,R,R,L,R], 1, 7, 136, 69, 135, []⟩,
   ⟨[L,L,R,R,L,R,R,L,R,R,L,R], 3, 0, 0, 0, 115, [L,L,R,R,L,R,R,L,R,R,L,R]⟩,
   ⟨[L,L,R,R,L,R,R,L,R,R,L,R], 0, 0, 0, 0, 115, [L,L,R,R,L,R,R,L,R,R,L,R]⟩,
   ⟨[L,L,R,R,L,R,R,L,R,L,R,R], 4, 2, 0, 137, 28, []⟩,
   ⟨[L,L,R,R,L,R,R,L,R,L,R,R], 0, 6, 26, 138, 28, []⟩,
   ⟨[L,L,R,R,L,R,R,L,R,L,R,R], 1, 5, 26, 137, 28, []⟩,
   ⟨[L,L,R,R,L,R,R,L,R,R,L,R], 1, 0, 0, 0, 115, [L,L,R,R,L,R,R,L,R,R,L,R]⟩,
   ⟨[L,R,L,R,R,L,R,R,L,R,L,R,R], 4, 2, 0, 139, 28, []⟩,
   ⟨[L,R,L,R,R,L,R,R,L,R,L,R,R], 0, 5, 26, 140, 28, []⟩,
   ⟨[L,R,L,R,R,L,R,R,L,R,L,R,R], 1, 5, 26, 139, 28, []⟩,
   ⟨[L,R,L,R,R,L,R,L,R,R,L,R,R], 4, 1, 0, 141, 28, []⟩,
   ⟨[L,R,L,R,R,L,R,L,R,R,L,R,R], 0, 6, 26, 142, 28, []⟩,
   ⟨[L,R,L,R,R,L,R,L,R,R,L,R,R], 1, 5, 26, 141, 28, []⟩,
   ⟨[L,L,R,R,L,R,R,L,R,L,R,R,L], 2, 5, 143, 14, 144, []⟩,
   ⟨[L,L,R,R,L,R,R,L,R,L,R,R,L], 0, 9, 145, 14, 144, []⟩,
   ⟨[L,R,L,R,R,L,R,R,L,R,L,R,R,L], 2, 5, 146, 14, 147, []⟩,
   ⟨[L,R,L,R,R,L,R,R,L,R,L,R,R,L], 0, 5, 148, 14, 147, []⟩,
   ⟨[L,R,L,R,R,L,R,L,R,R,L,R,R,L], 2, 4, 149, 14, 150, []⟩,
   ⟨[L,R,L,R,R,L,R,L,R,R,L,R,R,L], 0, 9, 151, 14, 150, []⟩,
   ⟨[L,L,R,R,L,R,R,L,R,L,R,R,L,R], 3, 3, 152, 69, 153, []⟩,
   ⟨[L,L,R,R,L,R,R,L,R,L,R,R,L,R], 0, 7, 154, 72, 153, []⟩,
   ⟨[L,L,R,R,L,R,R,L,R,L,R,R,L,R], 1, 7, 154, 69, 153, []⟩,
   ⟨[L,R,L,R,R,L,R,R,L,R,L,R,R,L,R], 3, 3, 155, 69, 156, []⟩,
   ⟨[L,R,L,R,R,L,R,R,L,R,L,R,R,L,R], 0, 6, 157, 72, 156, []⟩,
   ⟨[L,R,L,R,R,L,R,R,L,R,L,R,R,L,R], 1, 3, 157, 69, 156, []⟩,
   ⟨[L,R,L,R,R,L,R,L,R,R,L,R,R,L,R], 3, 2, 102, 158, 104, []⟩,
   ⟨[L,R,L,R,R,L,R,L,R,R,L,R,R,L,R], 0, 7, 105, 159, 104, []⟩,
   ⟨[L,R,L,R,R,L,R,L,R,R,L,R,R,L,R], 1, 7, 105, 158, 104, []⟩,
   ⟨[L,L,R,R,L,R,R,L,R,L,R,R,L,R,R], 4, 1, 0, 160, 28, []⟩,
   ⟨[L,L,R,R,L,R,R,L,R,L,R,R,L,R,R], 0, 5, 26, 161, 28, []⟩,
   ⟨[L,L,R,R,L,R,R,L,R,L,R,R,L,R,R], 1, 5, 26, 160, 28, []⟩,
   ⟨[L,R,L,R,R,L,R,R,L,R,L,R,R,L,R,R], 4, 0, 0, 0, 28, [L,R,L,R,R,L,R,R,L,R,L,R,R,L,R,R]⟩,
   ⟨[L,R,L,R,R,L,R,R,L,R,L,R,R,L,R,R], 0, 0, 0, 0, 28, [L,R,L,R,R,L,R,R,L,R,L,R,R,L,R,R]⟩,
   ⟨[L,R,L,R,R,L,R,R,L,R,L,R,R,L,R,R], 1, 0, 0, 0, 28, [L,R,L,R,R,L,R,R,L,R,L,R,R,L,R,R]⟩,
   ⟨[L,R,L,R,R,L,R,L,R,R,L,R,R,L,R,L], 2, 4, 0, 0, 119, [L,R,L,R,R,L,R,L,R,R,L,R,R,L,R,L]⟩,
   ⟨[L,R,L,R,R,L,R,L,R,R,L,R,R,L,R,L], 0, 4, 0, 0, 119, [L,R,L,R,R,L,R,L,R,R,L,R,R,L,R,L]⟩,
   ⟨[L,L,R,R,L,R,R,L,R,L,R,R,L,R,R,L], 2, 4, 0, 0, 89, [L,L,R,R,L,R,R,L,R,L,R,R,L,R,R,L]⟩,
   ⟨[L,L,R,R,L,R,R,L,R,L,R,R,L,R,R,L], 0, 4, 0, 0, 89, [L,L,R,R,L,R,R,L,R,L,R,R,L,R,R,L]⟩]

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
theorem certified : valid atlas=true := by decide +kernel

variable {s : State} {v : Point} {B K P T : Nat}

theorem window (h : ∀ i, T≤i → Safe s i) (n : Nat) :
    5*(reach s (T+n)-reach s T)≤3*n+14 := by
  obtain ⟨_,_,_,_,ht⟩ := account certified h n
  omega

theorem eventual (hf : FiniteSupport s.board) :
    ∃ M, ∀ T, M≤T → ∀ n, 5*(reach s (T+n)-reach s T)≤3*n+14 := by
  obtain ⟨M,hm⟩ := Late.cutoff hf
  exact ⟨M,fun _ ht => window (fun i hi => hm i (by omega))⟩

theorem translating (hp : 0<P) (h : HighwayFrom s T P v) (hb : Base s T P B)
    (g : Gate v B K) (hf : FiniteSupport s.board) :
    5*gain s (T+P*K) P≤3*P := by
  obtain ⟨M,hm⟩ := Late.eventual hf
  have ht := hm (max M (T+P*K)) (Nat.le_max_left _ _) (P*15)
  rw [temporal_blocks hp h hb g (Nat.le_max_right _ _) 15] at ht
  omega

#print axioms certified
#print axioms window
#print axioms eventual
#print axioms translating
end LangtonsAnt.Oblique.Clock.Snow.Late
