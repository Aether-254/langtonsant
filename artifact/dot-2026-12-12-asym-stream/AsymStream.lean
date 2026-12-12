import TwelveAsymFast
import WindowHash

namespace LangtonsAnt.Twelve.Energy.Certified.AsymStream

open WideWindow WideWindow.Online
open WideWindow.Online.Hashed (Extent Scan Matches seed_extent matches_init matches_next)

def view (freshMax : Int) (p : Point) (seen : Columns) : Bool :=
  let X := p.1-17
  decide (freshMax<X-5) &&
    (match summary seen (X-6) 24,summary seen X 18 with
      | some (lo,_),some (_,hi) => decide (hi≤lo+13)
      | _,_ => false)

theorem view_exact (s : FiniteState) (r : Direction) (n : Nat) :
    view ((Extent.ofSeed s).get r) (rotatePoint r (observe s n).head.pos) ((observe s n).columns r) = true
      ↔ ∃ X B, slope (rotateState r s.toState) X B n := by
  let t := rotateState r s.toState
  let p := (run t n).pos
  let X := p.1-17
  have hpos : rotatePoint r (observe s n).head.pos=p := by
    dsimp [p,t]
    rw [rotate_run]
    exact congrArg (fun q : State => rotatePoint r q.pos) (observe_head s n)
  have hend : p.1=X+17 := by dsimp [X]; omega
  have hsL : (p.1-(X-6)+1).toNat=24 := by omega
  have hsH : (p.1-X+1).toNat=18 := by omega
  have hL (lo hi : Int) :
      Bounded (summary ((observe s n).columns r) (X-6) 24) lo hi ↔ WideWindow.Guard t (X-6) p.1 lo hi n := by
    rw [← hsL]
    exact observe_summary s n r (X-6) p.1 lo hi (by omega)
  have hH (lo hi : Int) :
      Bounded (summary ((observe s n).columns r) X 18) lo hi ↔ WideWindow.Guard t X p.1 lo hi n := by
    rw [← hsH]
    exact observe_summary s n r X p.1 lo hi (by omega)
  have hseed : (Extent.ofSeed s).get r < X-5 ↔
      t.pos.1 < X-5 ∧ ∀ q : Point, X-5≤q.1 → t.board q=false := by
    have he := congrArg (fun b : Bool => b=true) (seed_extent s r (X-5))
    simp only [decide_eq_true_eq,Bool.and_eq_true,List.all_eq_true] at he
    rw [he]
    change (t.pos.1 < X-5 ∧ _) ↔ _
    constructor
    · rintro ⟨hx,hb⟩
      refine ⟨hx,fun q hq => ?_⟩
      change decide (rotatePoint (inverseRotation r) q ∈ s.black)=false
      apply decide_eq_false
      intro hm
      have hh := hb _ hm
      rw [inverse_rotatePoint] at hh
      omega
    · rintro ⟨hx,hb⟩
      refine ⟨hx,fun q hq => ?_⟩
      by_cases he : X-5 ≤ (rotatePoint r q).1
      · have hh := hb _ he
        simp [t,rotateState,FiniteState.toState,hq] at hh
      · omega
  unfold view
  rw [hpos]
  change ((decide ((Extent.ofSeed s).get r < X-5) &&
    (match summary ((observe s n).columns r) (X-6) 24,
      summary ((observe s n).columns r) X 18 with
    | some (lo,_),some (_,hi) => decide (hi≤lo+13)
    | _,_ => false)) = true) ↔ _
  generalize hA : summary ((observe s n).columns r) (X-6) 24 = A
  generalize hB : summary ((observe s n).columns r) X 18 = B
  rw [hA] at hL
  rw [hB] at hH
  cases A with
  | none =>
    have hbad := ((hL (weight p+1) (weight p)).1 trivial) n (Nat.le_refl _)
      (by change X-6≤p.1; omega) (Int.le_refl _)
    change weight p+1≤weight p ∧ _ at hbad
    omega
  | some a =>
    obtain ⟨lo,lhi⟩ := a
    cases B with
    | none =>
      have hbad := ((hH (weight p+1) (weight p)).1 trivial) n (Nat.le_refl _)
        (by change X≤p.1; omega) (Int.le_refl _)
      change weight p+1≤weight p ∧ _ at hbad
      omega
    | some b =>
      obtain ⟨hlo,hi⟩ := b
      simp only [Bounded] at hL hH
      simp only [Bool.and_eq_true,decide_eq_true_eq,hseed]
      constructor
      · rintro ⟨⟨hw,hb⟩,hwid⟩
        have gl := (hL lo lhi).1 ⟨Int.le_refl _,Int.le_refl _⟩
        have gu := (hH hlo (lo+13)).1 ⟨Int.le_refl _,hwid⟩
        refine ⟨X,lo,hw,hb,?_,hend⟩
        intro i hi hx hy
        rw [← hend] at hy
        exact ⟨(gl i hi hx hy).1,fun hz => (gu i hi hz hy).2⟩
      · rintro ⟨Y,b,hw,hb,g,he⟩
        change p.1=Y+17 at he
        have hy : Y=X := by omega
        subst Y
        change ∀ i, i≤n → X-6≤(run t i).pos.1 → (run t i).pos.1≤X+17 →
          b≤weight (run t i).pos ∧ (X≤(run t i).pos.1 → weight (run t i).pos≤b+13) at g
        have gl := (hL lo lhi).1 ⟨Int.le_refl _,Int.le_refl _⟩
        have gu := (hH hlo hi).1 ⟨Int.le_refl _,Int.le_refl _⟩
        have hl : b≤lo := ((hL b lhi).2 (fun i h1 hx hy =>
          ⟨(g i h1 hx (by rw [← hend]; exact hy)).1,(gl i h1 hx hy).2⟩)).1
        have hu : hi≤b+13 := ((hH hlo (b+13)).2 (fun i h1 hx hy =>
          ⟨(gu i h1 hx hy).1,(g i h1 (by omega) (by rw [← hend]; exact hy)).2 hx⟩)).2
        exact ⟨⟨hw,hb⟩,by omega⟩

def query (e : Extent) (o : Scan) : Bool :=
  [Direction.north,.east,.south,.west].any
    (fun r => view (e.get r) (rotatePoint r o.head.pos) (o.seen.get r))

def observeHash (s : FiniteState) : Nat → Scan
  | 0 => Scan.init s
  | n+1 => (observeHash s n).next

theorem observeHash_match (s : FiniteState) (n : Nat) : Matches (observeHash s n) (observe s n) := by
  induction n with
  | zero => exact matches_init s
  | succ n ih => exact matches_next ih

theorem query_eq_asymFast (s : FiniteState) (n : Nat) :
    query (Extent.ofSeed s) (observeHash s n) = asymFast s n := by
  have hm := observeHash_match s n
  have hp : (observeHash s n).head.pos=(observe s n).head.pos := congrArg State.pos hm.1
  apply Bool.eq_iff_iff.mpr
  rw [asymFast_spec]
  simp only [query,List.any_eq_true,hp,hm.2]
  constructor
  · rintro ⟨r,_,h⟩
    exact ⟨r,(view_exact s r n).1 h⟩
  · rintro ⟨r,h⟩
    exact ⟨r,by cases r <;> simp,(view_exact s r n).2 h⟩

#print axioms view_exact
#print axioms query_eq_asymFast

def seekFrom (e : Extent) (o : Scan) (n : Nat) : Nat → Option Nat
  | 0 => if query e o then some n else none
  | fuel+1 => if query e o then some n else seekFrom e o.next (n+1) fuel

def seek (s : FiniteState) (fuel : Nat) : Option Nat :=
  seekFrom (Extent.ofSeed s) (Scan.init s) 0 fuel

theorem seekFrom_exact (s : FiniteState) (fuel n j : Nat) :
    seekFrom (Extent.ofSeed s) (observeHash s n) n fuel = some j ↔
      n≤j ∧ j≤n+fuel ∧ asymFast s j = true ∧
        ∀ i, n≤i → i<j → asymFast s i = false := by
  let q := asymFast s
  change _ ↔ n≤j ∧ j≤n+fuel ∧ q j=true ∧ _
  induction fuel generalizing n with
  | zero =>
    rw [seekFrom,query_eq_asymFast]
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
    rw [seekFrom,query_eq_asymFast]
    change (if q n then some n else
      seekFrom (Extent.ofSeed s) (observeHash s (n+1)) (n+1) fuel) = some j ↔ _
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

theorem seek_exact (s : FiniteState) (fuel j : Nat) :
    seek s fuel = some j ↔ j≤fuel ∧ asymFast s j = true ∧
      ∀ i<j, asymFast s i = false := by
  change seekFrom (Extent.ofSeed s) (observeHash s 0) 0 fuel = some j ↔ _
  simp [seekFrom_exact]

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

theorem seek_standard (s : FiniteState) :
    EventuallyStandard s.toState ↔ ∃ fuel j, seek s fuel = some j := by
  rw [asymFast_exact]
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨j,hj,hq,hmin⟩ := first (P:=asymFast s) n ⟨n,Nat.le_refl _,hn⟩
    exact ⟨n,j,(seek_exact s n j).2 ⟨hj,hq,hmin⟩⟩
  · rintro ⟨n,j,h⟩
    exact ⟨j,((seek_exact s n j).1 h).2.1⟩

#print axioms seek_exact
#print axioms seek_standard

end LangtonsAnt.Twelve.Energy.Certified.AsymStream
