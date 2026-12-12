import WindowHash
import AxisCapture

namespace LangtonsAnt.FreshPieces.Seven.Rendezvous.Online

open EastExcursionReplay
open WideWindow.Online.Hashed (Head Extent seed_extent)

abbrev Counts := Std.HashMap Int Nat

def Counts.atCut (m : Counts) (x : Int) : Nat := m[x]?.getD 0

def advance (m : Counts) (p q : Int) : Counts :=
  if p < q then m.insert q (Counts.atCut m q + 1) else m

theorem step_dx (s : State) : (step s).pos.1 ≤ s.pos.1 + 1 := by
  change (move s.pos (step s).dir).1 ≤ _
  cases hd : (step s).dir <;> simp [move] <;> omega

theorem advance_at (m : Counts) (p q x : Int) (h : q≤p+1) :
    Counts.atCut (advance m p q) x =
      Counts.atCut m x + (if p<x ∧ x≤q then 1 else 0) := by
  by_cases hp : p<q
  · unfold advance
    rw [ite_eq_left hp]
    have he : (p<x ∧ x≤q) ↔ x=q := by omega
    by_cases hx : x=q
    · subst x
      simp [Counts.atCut,hp]
    · have hn : q≠x := Ne.symm hx
      simp [Counts.atCut,Std.HashMap.getElem?_insert,he,hx,hn]
  · have hn : ¬(p<x ∧ x≤q) := by omega
    simp [advance,hp,hn]

theorem eastEntries_succ (x : Int) (s : State) (n : Nat) :
    (eastEntries x s (n+1)).length = (eastEntries x s n).length +
      (if (run s n).pos.1<x ∧ x≤(run s (n+1)).pos.1 then 1 else 0) := by
  simp only [eastEntries,List.range_succ,List.filter_append,List.length_append]
  split <;> simp_all

structure Scan where
  head : Head
  counts : Counts

def Scan.init (s : FiniteState) : Scan := ⟨Head.init s,∅⟩

def Scan.next (o : Scan) (r : Direction) : Scan :=
  let u := o.head.step
  ⟨u,advance o.counts (rotatePoint r o.head.pos).1 (rotatePoint r u.pos).1⟩

def observe (s : FiniteState) (r : Direction) : Nat → Scan
  | 0 => Scan.init s
  | n+1 => (observe s r n).next r

theorem head_exact (s : FiniteState) (r : Direction) (n : Nat) :
    (observe s r n).head.toState = run s.toState n := by
  induction n with
  | zero => exact Head.init_exact s
  | succ n ih =>
    change (observe s r n).head.step.toState = _
    rw [Head.step_exact,ih]
    rfl

theorem head_x (s : FiniteState) (r : Direction) (n : Nat) :
    (rotatePoint r (observe s r n).head.pos).1 = (run (rotateState r s.toState) n).pos.1 := by
  rw [rotate_run]
  exact congrArg (fun q : State => (rotatePoint r q.pos).1) (head_exact s r n)

theorem counts_exact (s : FiniteState) (r : Direction) (x : Int) (n : Nat) :
    Counts.atCut (observe s r n).counts x = (eastEntries x (rotateState r s.toState) n).length := by
  induction n with
  | zero => simp [observe,Scan.init,Counts.atCut,eastEntries]
  | succ n ih =>
    change Counts.atCut (advance (observe s r n).counts
      (rotatePoint r (observe s r n).head.pos).1
      (rotatePoint r (observe s r (n+1)).head.pos).1) x = _
    rw [head_x,head_x,advance_at,ih,eastEntries_succ]
    exact step_dx (run (rotateState r s.toState) n)

def query (e : Extent) (o : Scan) (r : Direction) : Bool :=
  let X := (rotatePoint r o.head.pos).1 - 18
  decide (e.get r < X && Counts.atCut o.counts X ≤ 7)

theorem query_exact (s : FiniteState) (r : Direction) (n : Nat) :
    query (Extent.ofSeed s) (observe s r n) r = true ↔
      let t := rotateState r s.toState
      let X := (run t n).pos.1-18
      (t.pos.1 < X ∧ ∀ q : Point, X≤q.1 → t.board q = false) ∧
        (eastEntries X t n).length ≤ 7 := by
  simp only [query,decide_eq_true_eq,Bool.and_eq_true,head_x,counts_exact]
  let t := rotateState r s.toState
  let X := (run t n).pos.1-18
  change _ ↔ _
  have h := congrArg (fun b : Bool => b=true) (seed_extent s r X)
  have hc : (∀ q ∈ s.black, (rotatePoint r q).1 < X) ↔
      ∀ q : Point, X ≤ q.1 → t.board q = false := by
    constructor
    · intro h q hq
      change decide (rotatePoint (inverseRotation r) q ∈ s.black) = false
      apply decide_eq_false
      intro hm
      have hh := h _ hm
      rw [inverse_rotatePoint] at hh
      omega
    · intro h q hq
      by_cases hx : X ≤ (rotatePoint r q).1
      · have hh := h _ hx
        simp [t,rotateState,FiniteState.toState,hq] at hh
      · omega
  simp only [decide_eq_true_eq,Bool.and_eq_true,List.all_eq_true] at h
  change ((Extent.ofSeed s).get r < X ∧ _) ↔ _
  rw [h,hc]
  rfl

theorem query_sound (s : FiniteState) (r : Direction) (n : Nat)
    (h : query (Extent.ofSeed s) (observe s r n) r = true) :
    ∃ T, StandardHighwayFrom s.toState T (rotatePoint (inverseRotation r) (2,2)) := by
  obtain ⟨⟨hx,hf⟩,hc⟩ := (query_exact s r n).1 h
  exact rotated_sparse_cut r hx hf (by omega) hc

#print axioms counts_exact
#print axioms query_exact
#print axioms query_sound

def seekFrom (r : Direction) (e : Extent) (o : Scan) (n : Nat) : Nat → Option Nat
  | 0 => if query e o r then some n else none
  | fuel+1 => if query e o r then some n else seekFrom r e (o.next r) (n+1) fuel

def seek (s : FiniteState) (r : Direction) (fuel : Nat) : Option Nat :=
  seekFrom r (Extent.ofSeed s) (Scan.init s) 0 fuel

theorem seekFrom_exact (s : FiniteState) (r : Direction) (fuel n j : Nat) :
    seekFrom r (Extent.ofSeed s) (observe s r n) n fuel = some j ↔
      n≤j ∧ j≤n+fuel ∧ query (Extent.ofSeed s) (observe s r j) r = true ∧
        ∀ i, n≤i → i<j → query (Extent.ofSeed s) (observe s r i) r = false := by
  let q := fun i => query (Extent.ofSeed s) (observe s r i) r
  change _ ↔ n≤j ∧ j≤n+fuel ∧ q j=true ∧ _
  induction fuel generalizing n with
  | zero =>
    change (if q n then some n else none) = some j ↔ _
    rw [Nat.add_zero]
    cases h : q n <;> simp only [Bool.false_eq_true,ite_false,ite_true,reduceCtorEq,Option.some.injEq]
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
    change (if q n then some n else
      seekFrom r (Extent.ofSeed s) (observe s r (n+1)) (n+1) fuel) = some j ↔ _
    cases h : q n with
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
          change q n = false at hf
          simp [h] at hf
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      rw [ih]
      constructor
      · rintro ⟨ha,hb,hc,hd⟩
        refine ⟨by omega,by omega,hc,?_⟩
        intro i h1 h2
        by_cases he : i=n
        · subst i; exact h
        · exact hd i (by omega) h2
      · rintro ⟨ha,hb,hc,hd⟩
        have hne : j≠n := fun he => by subst j; simp [h] at hc
        exact ⟨by omega,by omega,hc,fun i h1 h2 => hd i (by omega) h2⟩

theorem seek_exact (s : FiniteState) (r : Direction) (fuel j : Nat) :
    seek s r fuel = some j ↔ j≤fuel ∧ query (Extent.ofSeed s) (observe s r j) r = true ∧
      ∀ i<j, query (Extent.ofSeed s) (observe s r i) r = false := by
  change seekFrom r (Extent.ofSeed s) (observe s r 0) 0 fuel = some j ↔ _
  simp [seekFrom_exact]

theorem seek_sound (s : FiniteState) (r : Direction) (fuel j : Nat) (h : seek s r fuel = some j) :
    ∃ T, StandardHighwayFrom s.toState T (rotatePoint (inverseRotation r) (2,2)) :=
  query_sound s r j ((seek_exact s r fuel j).1 h).2.1

theorem eastEntries_mono (X : Int) (s : State) {n m : Nat} (h : n≤m) :
    (eastEntries X s n).length≤(eastEntries X s m).length := by
  induction m with
  | zero =>
    have he : n=0 := by omega
    rw [he]
    exact Nat.le_refl _
  | succ m ih =>
    by_cases he : n=m+1
    · simp [he]
    · rw [eastEntries_succ]
      have := ih (by omega)
      omega

theorem hit_x (s : State) (K : Int) (hs : s.pos.1<K) (n : Nat) (hn : K≤(run s n).pos.1) :
    ∃ j≤n, (run s j).pos.1=K := by
  induction n with
  | zero =>
    change K≤s.pos.1 at hn
    omega
  | succ n ih =>
    by_cases h : K≤(run s n).pos.1
    · obtain ⟨i,hi,he⟩ := ih h
      exact ⟨i,by omega,he⟩
    · have hh := step_dx (run s n)
      change (run s (n+1)).pos.1 ≤ (run s n).pos.1+1 at hh
      exact ⟨n+1,Nat.le_refl _,by omega⟩

theorem query_witness_of_sparse_cut (s : FiniteState) (r : Direction) (X : Int) (n : Nat)
    (hx : (rotateState r s.toState).pos.1<X)
    (hf : ∀ p : Point, X≤p.1 → (rotateState r s.toState).board p=false)
    (hr : X+18≤(run (rotateState r s.toState) n).pos.1)
    (hc : (eastEntries X (rotateState r s.toState) n).length≤7) :
    ∃ j≤n, query (Extent.ofSeed s) (observe s r j) r = true := by
  let t := rotateState r s.toState
  obtain ⟨j,hj,he⟩ := hit_x t (X+18) (by change t.pos.1<X at hx; omega) n hr
  have he' : (run t j).pos.1-18=X := by omega
  refine ⟨j,hj,(query_exact s r j).2 ?_⟩
  change (t.pos.1 < (run t j).pos.1-18 ∧ _) ∧ _
  rw [he']
  exact ⟨⟨hx,hf⟩,Nat.le_trans (eastEntries_mono X t hj) hc⟩

private theorem first {P : Nat → Bool} (n : Nat) :
    (∃ i≤n, P i = true) → ∃ j≤n, P j = true ∧ ∀ i<j, P i = false := by
  induction n with
  | zero =>
    rintro ⟨i,hi,hP⟩
    have : i=0 := by omega
    subst i
    exact ⟨0,Nat.le_refl _,hP,fun i hi => (by omega : False).elim⟩
  | succ n ih =>
    intro h
    by_cases h' : ∃ i≤n, P i = true
    · obtain ⟨j,hj,hj',hmin⟩ := ih h'
      exact ⟨j,by omega,hj',hmin⟩
    · obtain ⟨i,hi,hP⟩ := h
      have hi' : i=n+1 := by
        by_cases h'' : i≤n
        · exact (h' ⟨i,h'',hP⟩).elim
        · omega
      subst i
      refine ⟨n+1,Nat.le_refl _,hP,?_⟩
      intro i hi
      cases hp : P i
      · rfl
      · exact (h' ⟨i,by omega,hp⟩).elim

theorem seek_complete (s : FiniteState) (r : Direction) (X : Int) (fuel : Nat)
    (hx : (rotateState r s.toState).pos.1<X)
    (hf : ∀ p : Point, X≤p.1 → (rotateState r s.toState).board p=false)
    (hr : X+18≤(run (rotateState r s.toState) fuel).pos.1)
    (hc : (eastEntries X (rotateState r s.toState) fuel).length≤7) :
    ∃ j, seek s r fuel = some j := by
  obtain ⟨j,hj,hq,hmin⟩ := first fuel (query_witness_of_sparse_cut s r X fuel hx hf hr hc)
  exact ⟨j,(seek_exact s r fuel j).2 ⟨hj,hq,hmin⟩⟩

#print axioms seek_exact
#print axioms seek_sound
#print axioms seek_complete
#print axioms query_witness_of_sparse_cut

end LangtonsAnt.FreshPieces.Seven.Rendezvous.Online
