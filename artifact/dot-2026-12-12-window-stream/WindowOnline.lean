import WideWindow
import Std.Data.HashMap.Lemmas

namespace LangtonsAnt.WideWindow.Online

abbrev Bounds := Int × Int
abbrev Columns := Std.HashMap Int Bounds

def Bounded (v : Option Bounds) (B H : Int) : Prop :=
  match v with
  | none => True
  | some q => B≤q.1 ∧ q.2≤H

def join (u v : Option Bounds) : Option Bounds :=
  match u,v with
  | none,v => v
  | u,none => u
  | some a,some b => some (min a.1 b.1,max a.2 b.2)

theorem bounded_join (a b : Option Bounds) (L H : Int) :
    Bounded (join a b) L H ↔ Bounded a L H ∧ Bounded b L H := by
  cases a <;> cases b <;> simp [Bounded,join,Int.le_min,Int.max_le,and_left_comm,and_assoc,and_comm]

def push (m : Columns) (p : Point) : Columns :=
  m.insert p.1 ((join m[p.1]? (some (weight p,weight p))).getD (weight p,weight p))

theorem push_at (m : Columns) (p : Point) (x L H : Int) :
    Bounded (push m p)[x]? L H ↔
      Bounded m[x]? L H ∧ (p.1=x → L≤weight p ∧ weight p≤H) := by
  by_cases h : p.1=x
  · subst x
    unfold push
    rw [Std.HashMap.getElem?_insert_self]
    have he : some ((join m[p.1]? (some (weight p,weight p))).getD (weight p,weight p)) =
        join m[p.1]? (some (weight p,weight p)) := by
      cases m[p.1]? <;> rfl
    rw [he,bounded_join]
    simp [Bounded]
  · unfold push
    rw [Std.HashMap.getElem?_insert]
    simp [h]

def summary (m : Columns) (x : Int) : Nat → Option Bounds
  | 0 => none
  | n+1 => join m[x]? (summary m (x+1) n)

theorem summary_exact (m : Columns) (x L H : Int) (n : Nat) :
    Bounded (summary m x n) L H ↔ ∀ j : Int, x≤j → j<x+n → Bounded m[j]? L H := by
  induction n generalizing x with
  | zero => simp [summary,Bounded]; exact fun j hj hj' => (by omega : False).elim
  | succ n ih =>
    simp only [summary,bounded_join,ih]
    constructor
    · rintro ⟨h₁,h₂⟩ j hj hj'
      by_cases he : j=x
      · simpa only [he] using h₁
      · exact h₂ j (by omega) (by omega)
    · intro h
      exact ⟨h x (by omega) (by omega),fun j hj hj' => h j (by omega) (by omega)⟩

/-- A strict four-field tuple rather than a function carrying deferred
updates. In the executable each point is recorded immediately. -/
structure FourColumns where
  north : Columns
  east : Columns
  south : Columns
  west : Columns

def FourColumns.get (m : FourColumns) : Direction → Columns
  | .north => m.north
  | .east => m.east
  | .south => m.south
  | .west => m.west

def FourColumns.build (f : Direction → Columns) : FourColumns :=
  ⟨f .north, f .east, f .south, f .west⟩

theorem FourColumns.get_build (f : Direction → Columns) (r : Direction) :
    (FourColumns.build f).get r = f r := by
  cases r <;> rfl

structure Observer where
  head : FiniteState
  seen : FourColumns

def Observer.columns (o : Observer) (r : Direction) : Columns := o.seen.get r

def Observer.init (s : FiniteState) : Observer :=
  ⟨s, FourColumns.build (fun r => push ∅ (rotatePoint r s.pos))⟩

def Observer.next (o : Observer) : Observer :=
  let u := o.head.step
  ⟨u, FourColumns.build (fun r => push (o.columns r) (rotatePoint r u.pos))⟩

theorem Observer.init_columns (s : FiniteState) (r : Direction) :
    (Observer.init s).columns r = push ∅ (rotatePoint r s.pos) :=
  FourColumns.get_build _ _

theorem Observer.next_columns (o : Observer) (r : Direction) :
    o.next.columns r = push (o.columns r) (rotatePoint r o.head.step.pos) :=
  FourColumns.get_build _ _

def observe (s : FiniteState) : Nat → Observer
  | 0 => Observer.init s
  | n+1 => (observe s n).next

theorem observe_head (s : FiniteState) (n : Nat) :
    (observe s n).head.toState = run s.toState n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (observe s n).head.step.toState = _
    rw [FiniteState.toState_step,ih]
    rfl

theorem observe_columns (s : FiniteState) (n : Nat) (r : Direction) (x L H : Int) :
    Bounded ((observe s n).columns r)[x]? L H ↔
      ∀ i≤n, (run (rotateState r s.toState) i).pos.1=x →
        L≤weight (run (rotateState r s.toState) i).pos ∧ weight (run (rotateState r s.toState) i).pos≤H := by
  induction n with
  | zero =>
    rw [observe,Observer.init_columns,push_at,Std.HashMap.getElem?_empty]
    simp only [Bounded,true_and,Nat.le_zero,forall_eq,run_zero]
    rfl
  | succ n ih =>
    rw [observe,Observer.next_columns,push_at,ih]
    have hpos : rotatePoint r (observe s n).head.step.pos = (run (rotateState r s.toState) (n+1)).pos := by
      rw [rotate_run]
      exact congrArg (fun q : State => rotatePoint r q.pos) (observe_head s (n+1))
    rw [hpos]
    constructor
    · intro h i hi hx
      by_cases he : i=n+1
      · subst i; exact h.2 hx
      · exact h.1 i (by omega) hx
    · intro h
      exact ⟨fun i hi => h i (by omega),h (n+1) (Nat.le_refl _)⟩

theorem observe_summary (s : FiniteState) (N : Nat) (r : Direction)
    (X Y B H : Int) (h : X≤Y) :
    Bounded (summary ((observe s N).columns r) X (Y-X+1).toNat) B H ↔
      Guard (rotateState r s.toState) X Y B H N := by
  rw [summary_exact]
  constructor
  · intro h i hi hx hy
    exact (observe_columns s N r _ B H).1
      (h (run (rotateState r s.toState) i).pos.1 hx (by omega)) i hi rfl
  · intro hs x hx hx'
    apply (observe_columns s N r _ B H).2
    intro i hi hi'
    apply hs i hi <;> omega

#print axioms observe_summary

def view (s : FiniteState) (o : Observer) (r : Direction) (W M k : Nat) : Bool :=
  let x := (rotatePoint r o.head.pos).1 - k
  let L := x-M
  decide ((rotatePoint r s.pos).1 < L) &&
    s.black.all (fun q => decide ((rotatePoint r q).1 < L)) &&
    (match summary (o.columns r) L (k+M+1) with
     | none => false
     | some (lo,hi) => decide (hi≤lo+W))

theorem view_exact (s : FiniteState) (N : Nat) (r : Direction) (W M k : Nat) :
    view s (observe s N) r W M k = true ↔
      ∃ X B, Window (rotateState r s.toState) W M k X B N ∧
        (run (rotateState r s.toState) N).pos.1 = X+k := by
  let t := rotateState r s.toState
  let p := (run t N).pos
  let X := p.1-k
  have hp : rotatePoint r (observe s N).head.pos = p := by
    dsimp [p,t]
    rw [rotate_run]
    exact congrArg (fun q : State => rotatePoint r q.pos) (observe_head s N)
  have he : p.1 = X+k := by dsimp [X]; omega
  have hlen : (p.1-(X-M)+1).toNat = k+M+1 := by omega
  have hclear : (∀ q ∈ s.black, (rotatePoint r q).1 < X-M) ↔
      ∀ q : Point, X-M ≤ q.1 → t.board q = false := by
    constructor
    · intro h q hq
      change decide (rotatePoint (inverseRotation r) q ∈ s.black) = false
      apply decide_eq_false
      intro hmem
      have hh := h _ hmem
      rw [inverse_rotatePoint] at hh
      omega
    · intro h q hq
      by_cases hx : X-M ≤ (rotatePoint r q).1
      · have hh := h _ hx
        simp [t,rotateState,FiniteState.toState,hq] at hh
      · omega
  have hg (B H : Int) :
      Bounded (summary ((observe s N).columns r) (X-M) (k+M+1)) B H ↔
        Guard t (X-M) p.1 B H N := by
    rw [← hlen]
    exact observe_summary s N r (X-M) p.1 B H (by omega)
  unfold view
  rw [hp]
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  change ((t.pos.1 < X-M ∧ _) ∧ _) ↔ _
  rw [hclear]
  generalize hq : summary ((observe s N).columns r) (X-M) (k+M+1) = q
  rw [hq] at hg
  cases q with
  | none =>
    have hbad := ((hg (weight p+1) (weight p)).1 trivial) N (Nat.le_refl _)
      (by change X-M ≤ p.1; omega) (Int.le_refl _)
    change weight p+1 ≤ weight p ∧ _ at hbad
    omega
  | some q =>
    obtain ⟨lo,hi⟩ := q
    simp only [Bounded] at hg
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hs,hb⟩,hw⟩
      have g := (hg lo (lo+W)).1 ⟨Int.le_refl _,hw⟩
      rw [he] at g
      exact ⟨X,lo,⟨hs,hb,g,Int.le_of_eq he.symm⟩,he⟩
    · rintro ⟨Y,B,⟨hs,hb,g,_⟩,hY⟩
      change p.1 = Y+k at hY
      have hXY : Y = X := by omega
      subst Y
      rw [← he] at g
      have := (hg B (B+W)).2 g
      exact ⟨⟨hs,hb⟩,by omega⟩

def query (s : FiniteState) (o : Observer) (W M k : Nat) : Bool :=
  [Direction.north,.east,.south,.west].any (fun r => view s o r W M k)

theorem query_eq_fast (s : FiniteState) (W M k N : Nat) :
    query s (observe s N) W M k = fast s W M k N := by
  apply Bool.eq_iff_iff.mpr
  rw [fast_eq_detect,detect_exact]
  simp only [query,List.any_eq_true,view_exact]
  constructor
  · rintro ⟨r,_,h⟩
    exact ⟨r,h⟩
  · rintro ⟨r,h⟩
    exact ⟨r,by cases r <;> simp,h⟩

#print axioms view_exact
#print axioms query_eq_fast

/-- Scan a bounded sequence of observation times, carrying the observer
rather than restarting the simulation after each query. -/
def seekFrom (s : FiniteState) (W M k : Nat) (o : Observer) (n : Nat) :
    Nat → Option Nat
  | 0 => if query s o W M k then some n else none
  | fuel+1 =>
    if query s o W M k then some n
    else seekFrom s W M k o.next (n+1) fuel

def seek (s : FiniteState) (W M k fuel : Nat) : Option Nat :=
  seekFrom s W M k (Observer.init s) 0 fuel

theorem seekFrom_exact (s : FiniteState) (W M k n fuel j : Nat) :
    seekFrom s W M k (observe s n) n fuel = some j ↔
      n≤j ∧ j≤n+fuel ∧ fast s W M k j = true ∧
      ∀ i, n≤i → i<j → fast s W M k i = false := by
  induction fuel generalizing n with
  | zero =>
    simp only [seekFrom,query_eq_fast,Nat.add_zero]
    cases h : fast s W M k n <;> simp only [Bool.false_eq_true,ite_false,ite_true,reduceCtorEq,
      Option.some.injEq]
    · exact (iff_false_intro (by
      rintro ⟨h1,h2,h3,_⟩
      have : j=n := by omega
      subst j
      simp [h] at h3)).symm
    · constructor
      · intro he
        subst j
        exact ⟨Nat.le_refl _,Nat.le_refl _,h,fun i h1 h2 => (by omega : False).elim⟩
      · intro hh
        omega
  | succ fuel ih =>
    simp only [seekFrom,query_eq_fast]
    cases h : fast s W M k n with
    | true =>
      simp only [ite_true,Option.some.injEq]
      constructor
      · intro he
        subst j
        exact ⟨Nat.le_refl _,by omega,h,fun i h1 h2 => (by omega : False).elim⟩
      · intro hh
        by_cases hn : n=j
        · exact hn
        · have hf := hh.2.2.2 n (Nat.le_refl _) (by omega)
          simp [h] at hf
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      change (seekFrom s W M k (observe s (n+1)) (n+1) fuel = some j) ↔ _
      rw [ih]
      constructor
      · rintro ⟨ha,hb,hc,hd⟩
        refine ⟨by omega,by omega,hc,?_⟩
        intro i h1 h2
        by_cases he : i=n
        · simpa [he] using h
        · exact hd i (by omega) h2
      · rintro ⟨ha,hb,hc,hd⟩
        have hne : j ≠ n := fun he => by subst j; simp [h] at hc
        exact ⟨by omega,by omega,hc,fun i h1 h2 => hd i (by omega) h2⟩

theorem seek_exact (s : FiniteState) (W M k fuel j : Nat) :
    seek s W M k fuel = some j ↔ j≤fuel ∧ fast s W M k j = true ∧
      ∀ i<j, fast s W M k i = false := by
  change seekFrom s W M k (observe s 0) 0 fuel = some j ↔ _
  simp [seekFrom_exact]

#print axioms seek_exact

end LangtonsAnt.WideWindow.Online
