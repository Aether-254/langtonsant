import FreshVolume
import RadiusChoices

/-!
# Local certificates for initially white discoveries

A tail of the read history is enough to enforce a short return:
if it describes a path whose endpoint is the initial point and
whose intermediate points all differ from it, the next reading
is forced and the queried point cannot be new.
-/
namespace LangtonsAnt.Oblique.Clock.Snow
open Ink Review Survey

def Tail (s : State) (n : Nat) (xs : List Bool) : Prop :=
  ∃ t, t+xs.length=n ∧ Shows (run s t) xs

def bits (xs : List Bool) (i : Nat) := xs[i]?.getD false

def closes (xs : List Bool) :=
  decide (0<xs.length) &&
  (List.range xs.length).all fun i =>
    decide (wordPos (bits xs) i=wordPos (bits xs) xs.length ↔ i=0)

variable {s : State} {n i : Nat} {xs ys : List Bool}

theorem read_add (s : State) (t i : Nat) :
    readColor (run s t) i=readColor s (t+i) := by
  unfold readColor
  rw [run_add]

theorem Tail.empty (s : State) : Tail s 0 [] :=
  ⟨0,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem Tail.extend (h : Tail s n xs) : Tail s (n+1) (xs++[readColor s n]) := by
  obtain ⟨t,rfl,hx⟩ := h
  refine ⟨t,by simp [Nat.add_assoc],?_⟩
  rw [←read_add]
  exact hx.grow

theorem Tail.keep (h : Tail s n xs) (hs : ys.isSuffixOf xs=true) : Tail s n ys := by
  obtain ⟨zs,rfl⟩ := List.isSuffixOf_iff_suffix.mp hs
  obtain ⟨t,rfl,hx⟩ := h
  refine ⟨t+zs.length,by simp [Nat.add_assoc],?_⟩
  intro i hi
  have hm := hx (zs.length+i) (by simp;omega)
  rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,read_add] at hm
  rwa [read_add,Nat.add_assoc]

private theorem geometry (hx : Shows s xs) (hc : closes xs=true) :
    0<xs.length ∧ (∀ i, i<xs.length → ((run s i).pos=(run s xs.length).pos ↔ i=0)) := by
  simp only [closes,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hc
  have hw (j : Nat) (hj : j≤xs.length) :
      wordPos (bits xs) j=wordPos (readColor s) j := by
    apply congrArg Prod.fst
    apply wordTrace_congr
    intro l hl
    simp only [bits,hx l (by omega),Option.getD_some]
  refine ⟨hc.1,?_⟩
  intro j hj
  have he := hc.2 j hj
  rwa [hw j (by omega),hw _ (Nat.le_refl _),frame_eq] at he

private theorem again (hx : Shows s xs) (hc : closes xs=true) :
    s.pos=(run s xs.length).pos ∧ readColor s xs.length=(!bits xs 0) := by
  obtain ⟨hp,he⟩ := geometry hx hc
  have hm : s.pos=(run s xs.length).pos := (he 0 hp).mpr rfl
  have ha : ∀ i, i<xs.length-1 → (run (run s 1) i).pos≠s.pos := by
    intro i hi h
    rw [←run_add,hm] at h
    have := (he (1+i) (by omega)).mp h
    omega
  have hb := board_unchanged_of_avoids (run s 1) s.pos (xs.length-1) ha
  rw [←run_add,Nat.add_sub_of_le hp] at hb
  refine ⟨hm,?_⟩
  change (run s xs.length).board (run s xs.length).pos=_
  rw [←hm,hb,bits,hx _ hp]
  exact flip_same _ _

theorem Tail.forced (h : Tail s n xs) (hc : closes xs=true) :
    Survey.fresh s n=false ∧ readColor s n=(!bits xs 0) := by
  obtain ⟨t,rfl,hx⟩ := h
  obtain ⟨hm,hb⟩ := again hx hc
  have hp := (geometry hx hc).1
  rw [←run_add] at hm
  rw [read_add] at hb
  exact ⟨Bool.eq_false_iff.mpr (fun e => fresh_iff.mp e t (by omega) hm),hb⟩

#print axioms Tail.extend
#print axioms Tail.keep
#print axioms Tail.forced
end LangtonsAnt.Oblique.Clock.Snow

/-!
# An independently checkable suffix automaton

A row knows a suffix and stores a nonnegative credit. A certified
loop needs just the physically possible transition, paying nothing
for discovery; ordinary rows can charge a potential discovery at
every white reading. The table is not trusted.
-/
namespace LangtonsAnt.Oblique.Clock.Snow
open Survey

structure Row where
  past : List Bool
  credit : Nat
  right : Nat
  left : Nat
  cue : List Bool

def edge (tab : List Row) (x : Row) (b : Bool) (a : Nat) :=
  match tab[if b then x.left else x.right]? with
  | none => false
  | some y => y.past.isSuffixOf (x.past++[b]) && decide (8*a+y.credit≤5+x.credit)

def legal (tab : List Row) (x : Row) :=
  if x.cue=[] then edge tab x false 1 && edge tab x true 0
  else x.cue.isSuffixOf x.past && closes x.cue && edge tab x (!bits x.cue 0) 0

def check (tab : List Row) :=
  tab.any (fun x => decide (x.past=[] ∧ x.credit≤17)) && tab.all (legal tab)

def white (s : State) (n : Nat) := (arrivals s (fun p => !s.board p) n).length

def tick (s : State) (n : Nat) := if Survey.fresh s n && !readColor s n then 1 else 0

variable {s : State} {n a : Nat} {tab : List Row} {x : Row}

theorem white_step (s : State) (n : Nat) : white s (n+1)=white s n+tick s n := by
  unfold white tick
  rw [advance]
  cases he : Survey.fresh s n with
  | false => rfl
  | true => rw [(fresh_iff.mp he).ink]

private theorem along (h : Tail s n x.past) (he : edge tab x (readColor s n) a=true)
    (ha : tick s n≤a) :
    ∃ y∈tab, Tail s (n+1) y.past ∧ 8*tick s n+y.credit≤5+x.credit := by
  unfold edge at he
  split at he
  · contradiction
  next y hy =>
    rw [Bool.and_eq_true,decide_eq_true_eq] at he
    exact ⟨y,List.mem_of_getElem? hy,h.extend.keep he.1,by omega⟩

theorem transition (h : Tail s n x.past) (hl : legal tab x=true) :
    ∃ y∈tab, Tail s (n+1) y.past ∧ 8*tick s n+y.credit≤5+x.credit := by
  unfold legal at hl
  split at hl
  · rw [Bool.and_eq_true] at hl
    cases he : readColor s n with
    | false =>
      refine along (a:=1) h ?_ ?_
      · rw [he];exact hl.1
      · unfold tick;split <;> omega
    | true =>
      refine along (a:=0) h ?_ ?_
      · rw [he];exact hl.2
      · simp [tick,he]
  · rw [Bool.and_eq_true,Bool.and_eq_true] at hl
    obtain ⟨hf,he⟩ := (h.keep hl.1.1).forced hl.1.2
    refine along (a:=0) h ?_ ?_
    · rw [he];exact hl.2
    · simp [tick,hf]

theorem accounting (hc : check tab=true) (s : State) (n : Nat) :
    ∃ x∈tab, Tail s n x.past ∧ 8*white s n+x.credit≤5*n+17 := by
  simp only [check,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,decide_eq_true_eq] at hc
  induction n with
  | zero =>
    obtain ⟨x,hx,hp,ht⟩ := hc.1
    refine ⟨x,hx,?_,?_⟩
    · rw [hp];exact Tail.empty s
    · simpa [white,arrivals] using ht
  | succ n ih =>
    obtain ⟨x,hx,hp,ht⟩ := ih
    obtain ⟨y,hy,hh,he⟩ := transition hp (hc.2 x hx)
    exact ⟨y,hy,hh,by rw [white_step];omega⟩

theorem ceiling (hc : check tab=true) (s : State) (n : Nat) :
    8*white s n≤5*n+17 := by
  obtain ⟨x,_,_,h⟩ := accounting hc s n
  omega

#print axioms white_step
#print axioms transition
#print axioms accounting
#print axioms ceiling
end LangtonsAnt.Oblique.Clock.Snow

/-!
Seven concrete return tests suffice to bound initially white
discoveries, on every initial coloring. Each cue, suffix relation,
and charge is checked by kernel reduction.
-/
namespace LangtonsAnt.Oblique.Clock.Snow

private def R := false
private def L := true

def table : List Row :=
  [⟨[], 17, 2, 1, []⟩,
   ⟨[L], 11, 3, 1, []⟩,
   ⟨[R], 14, 4, 1, []⟩,
   ⟨[L,R], 8, 6, 5, []⟩,
   ⟨[R,R], 11, 8, 7, []⟩,
   ⟨[L,R,L], 11, 9, 1, []⟩,
   ⟨[L,R,R], 5, 11, 10, []⟩,
   ⟨[R,R,L], 11, 12, 1, []⟩,
   ⟨[R,R,R], 8, 14, 13, []⟩,
   ⟨[L,R,L,R], 8, 15, 5, []⟩,
   ⟨[L,R,R,L], 10, 16, 1, []⟩,
   ⟨[L,R,R,R], 0, 14, 13, [L,R,R,R]⟩,
   ⟨[R,R,L,R], 8, 17, 5, []⟩,
   ⟨[R,R,R,L], 10, 18, 1, []⟩,
   ⟨[R,R,R,R], 5, 14, 13, [R,R,R,R]⟩,
   ⟨[L,R,L,R,R], 5, 11, 19, []⟩,
   ⟨[L,R,R,L,R], 7, 20, 5, []⟩,
   ⟨[R,R,L,R,R], 5, 11, 21, []⟩,
   ⟨[R,R,R,L,R], 7, 22, 5, []⟩,
   ⟨[L,R,L,R,R,L], 10, 23, 1, []⟩,
   ⟨[L,R,R,L,R,R], 4, 11, 24, []⟩,
   ⟨[R,R,L,R,R,L], 10, 25, 1, []⟩,
   ⟨[R,R,R,L,R,R], 4, 11, 26, []⟩,
   ⟨[L,R,L,R,R,L,R], 7, 27, 5, []⟩,
   ⟨[L,R,R,L,R,R,L], 9, 28, 1, []⟩,
   ⟨[R,R,L,R,R,L,R], 7, 29, 5, []⟩,
   ⟨[R,R,R,L,R,R,L], 9, 30, 1, []⟩,
   ⟨[L,R,L,R,R,L,R,R], 4, 11, 31, []⟩,
   ⟨[L,R,R,L,R,R,L,R], 6, 33, 32, []⟩,
   ⟨[R,R,L,R,R,L,R,R], 4, 11, 34, []⟩,
   ⟨[R,R,R,L,R,R,L,R], 6, 35, 5, []⟩,
   ⟨[L,R,L,R,R,L,R,R,L], 9, 36, 1, []⟩,
   ⟨[L,R,R,L,R,R,L,R,L], 10, 37, 1, []⟩,
   ⟨[L,R,R,L,R,R,L,R,R], 3, 11, 38, []⟩,
   ⟨[R,R,L,R,R,L,R,R,L], 9, 39, 1, []⟩,
   ⟨[R,R,R,L,R,R,L,R,R], 3, 11, 40, []⟩,
   ⟨[L,R,L,R,R,L,R,R,L,R], 6, 41, 32, []⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R], 7, 42, 5, []⟩,
   ⟨[L,R,R,L,R,R,L,R,R,L], 8, 43, 1, []⟩,
   ⟨[R,R,L,R,R,L,R,R,L,R], 6, 44, 32, []⟩,
   ⟨[R,R,R,L,R,R,L,R,R,L], 8, 45, 1, []⟩,
   ⟨[L,R,L,R,R,L,R,R,L,R,R], 3, 11, 46, []⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R], 4, 11, 47, []⟩,
   ⟨[L,R,R,L,R,R,L,R,R,L,R], 5, 48, 32, []⟩,
   ⟨[R,R,L,R,R,L,R,R,L,R,R], 3, 11, 49, []⟩,
   ⟨[R,R,R,L,R,R,L,R,R,L,R], 5, 50, 32, []⟩,
   ⟨[L,R,L,R,R,L,R,R,L,R,R,L], 0, 43, 1, [L,R,L,R,R,L,R,R,L,R,R,L]⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R,L], 9, 51, 1, []⟩,
   ⟨[L,R,R,L,R,R,L,R,R,L,R,R], 0, 11, 49, [L,R,R,L,R,R,L,R,R,L,R,R]⟩,
   ⟨[R,R,L,R,R,L,R,R,L,R,R,L], 6, 43, 1, [R,R,L,R,R,L,R,R,L,R,R,L]⟩,
   ⟨[R,R,R,L,R,R,L,R,R,L,R,R], 1, 11, 49, [R,R,R,L,R,R,L,R,R,L,R,R]⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R,L,R], 6, 52, 5, []⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R,L,R,R], 3, 11, 53, []⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R,L,R,R,L], 6, 54, 1, []⟩,
   ⟨[L,R,R,L,R,R,L,R,L,R,R,L,R,R,L,R], 0, 41, 32, [L,R,R,L,R,R,L,R,L,R,R,L,R,R,L,R]⟩]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem checked : check table=true := by decide +kernel

theorem bound (s : State) (n : Nat) : 8*white s n≤5*n+17 :=
  ceiling checked s n

def notch : FiniteState := ⟨[(0,1)],(0,0),.north⟩

set_option maxHeartbeats 1200000 in
theorem sample : white notch.toState 11=9 := by decide +kernel

theorem sharp (b : Nat) :
    (∀ f : FiniteState, ∀ n, 8*white f.toState n≤5*n+b) ↔ 17≤b := by
  constructor
  · intro h
    have hl := h notch 11
    rw [sample] at hl
    omega
  · intro hb f n
    have := bound f.toState n
    omega

#print axioms checked
#print axioms bound
#print axioms sample
#print axioms sharp
end LangtonsAnt.Oblique.Clock.Snow

/-!
# Uniform bounds on arbitrary windows

The finite-support corollary is not restricted to highways. After
the last first visit to an initially black site, the same constants
hold in every subsequent time window, counting all discoveries.
-/
namespace LangtonsAnt.Oblique.Clock.Snow
open Growth Survey Ink

variable {s : State} {T i n B P K : Nat} {v : Point} {ps : List Point}

theorem shift (h : First s (T+i)) : First (run s T) i := by
  intro j hj he
  rw [←run_add,←run_add] at he
  exact h (T+j) (by omega) he

theorem tick_shift (s : State) (T i : Nat) : tick s (T+i)≤tick (run s T) i := by
  unfold tick
  rw [read_add]
  split
  next h =>
    rw [Bool.and_eq_true] at h
    have hf := fresh_iff.mpr (shift (fresh_iff.mp h.1))
    rw [hf,h.2]
    exact Nat.le_refl _
  next => exact Nat.zero_le _

theorem white_window (s : State) (T n : Nat) :
    8*(white s (T+n)-white s T)≤5*n+17 := by
  have h : white s (T+n)≤white s T+white (run s T) n := by
    induction n with
    | zero => rw [Nat.add_zero];exact Nat.le_add_right _ _
    | succ n ih =>
      rw [←Nat.add_assoc,white_step,white_step]
      have := tick_shift s T n
      omega
  have := bound (run s T) n
  omega

theorem early (s : State) (n : Nat) : white s n≤reach s n := by
  apply (Survey.unique s _ n).length_le_of_subset
  intro p hp
  exact arrivals_iff.mpr ⟨(arrivals_iff.mp hp).1,rfl⟩

theorem charge (hc : ∀ p, s.board p=true → p∈ps) (n : Nat) :
    reach s n≤white s n+ps.length := by
  unfold white reach
  rw [←List.length_append]
  apply (Survey.unique s _ n).length_le_of_subset
  intro p hp
  apply List.mem_append.mpr
  cases h : s.board p with
  | false => exact .inl (arrivals_iff.mpr ⟨(arrivals_iff.mp hp).1,by simp [h]⟩)
  | true => exact .inr (hc p h)

theorem every (hc : ∀ p, s.board p=true → p∈ps) (T n : Nat) :
    8*(reach s (T+n)-reach s T)≤5*n+17+8*ps.length := by
  have hw := white_window s T n
  have he := early s T
  have ha := charge hc (T+n)
  omega

theorem away (s : State) (ps : List Point) :
    ∃ T, ∀ i, T≤i → First s i → (run s i).pos∉ps := by
  induction ps with
  | nil => exact ⟨0,fun _ _ _ => List.not_mem_nil⟩
  | cons p ps ih =>
    obtain ⟨T,ht⟩ := ih
    by_cases h : ∃ t, (run s t).pos=p
    · obtain ⟨t,he⟩ := h
      refine ⟨max T (t+1),?_⟩
      intro i hi hf hm
      rcases List.mem_cons.mp hm with hp|hp
      · exact hf t (by omega) (he.trans hp.symm)
      · exact ht i (by omega) hf hp
    · refine ⟨T,?_⟩
      intro i hi hf hm
      rcases List.mem_cons.mp hm with hp|hp
      · exact h ⟨i,hp⟩
      · exact ht i hi hf hp

theorem eventual (hf : FiniteSupport s.board) :
    ∃ M, ∀ T, M≤T → ∀ n, 8*(reach s (T+n)-reach s T)≤5*n+17 := by
  obtain ⟨ps,hc⟩ := hf
  obtain ⟨M,hm⟩ := away s ps
  refine ⟨M,?_⟩
  intro T hT n
  have h : reach s (T+n)+white s T=white s (T+n)+reach s T := by
    induction n with
    | zero => rw [Nat.add_zero,Nat.add_comm]
    | succ n ih =>
      unfold reach white at ih ⊢
      rw [←Nat.add_assoc,advance,advance]
      cases he : Survey.fresh s (T+n) with
      | false => simp only [Bool.false_and,Bool.false_eq_true,ite_false,Nat.add_zero];exact ih
      | true =>
        have hx := hm (T+n) (by omega) (fresh_iff.mp he)
        have hb : s.board (run s (T+n)).pos=false :=
          Bool.eq_false_iff.mpr (fun h => hx (hc _ h))
        rw [hb]
        simp only [Bool.not_false,Bool.true_and,ite_true]
        omega
  have := white_window s T n
  omega

theorem translating (hp : 0<P) (h : HighwayFrom s T P v) (hb : Base s T P B)
    (g : Gate v B K) (hf : FiniteSupport s.board) :
    8*gain s (T+P*K) P≤5*P := by
  obtain ⟨M,hm⟩ := eventual hf
  have ht := hm (max M (T+P*K)) (Nat.le_max_left _ _) (P*18)
  rw [temporal_blocks hp h hb g (Nat.le_max_right _ _) 18] at ht
  omega

#print axioms shift
#print axioms white_window
#print axioms early
#print axioms charge
#print axioms every
#print axioms away
#print axioms eventual
#print axioms translating
end LangtonsAnt.Oblique.Clock.Snow
