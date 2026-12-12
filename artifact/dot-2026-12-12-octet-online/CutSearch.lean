import FreshCount
import OctetCapture

namespace LangtonsAnt.FreshPieces.CutSearch
open EastExcursionReplay
open WideWindow.Online.Hashed (Extent seed_extent)
open Seven.Rendezvous.Online (Scan observe Counts head_x counts_exact hit_x eastEntries_mono)

def queryWith (reach cap : Nat) (e : Extent) (o : Scan) (r : Direction) : Bool :=
  let X := (rotatePoint r o.head.pos).1 - reach
  decide (e.get r < X && Counts.atCut o.counts X ≤ cap)

theorem queryWith_exact (reach cap : Nat) (s : FiniteState) (r : Direction) (n : Nat) :
    queryWith reach cap (Extent.ofSeed s) (observe s r n) r = true ↔
      let t := rotateState r s.toState
      let X := (run t n).pos.1-reach
      (t.pos.1 < X ∧ ∀ q : Point, X≤q.1 → t.board q = false) ∧
        (eastEntries X t n).length ≤ cap := by
  simp only [queryWith,decide_eq_true_eq,Bool.and_eq_true,head_x,counts_exact]
  let t := rotateState r s.toState
  let X := (run t n).pos.1-reach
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

def findFrom {α : Type} (next : α→α) (q : α→Bool) (o : α) (n : Nat) : Nat→Option Nat
  | 0 => if q o then some n else none
  | fuel+1 => if q o then some n else findFrom next q (next o) (n+1) fuel

theorem findFrom_exact {α : Type} (next : α→α) (q : α→Bool) (seq : Nat→α)
    (hs : ∀ n, next (seq n)=seq (n+1)) (fuel n j : Nat) :
    findFrom next q (seq n) n fuel = some j ↔
      n≤j ∧ j≤n+fuel ∧ q (seq j)=true ∧ ∀ i, n≤i → i<j → q (seq i)=false := by
  induction fuel generalizing n with
  | zero =>
    simp only [findFrom,Nat.add_zero]
    cases h : q (seq n) <;> simp only [Bool.false_eq_true,ite_false,ite_true,reduceCtorEq,Option.some.injEq]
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
    simp only [findFrom,hs]
    cases h : q (seq n) with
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

def seek (reach cap : Nat) (s : FiniteState) (r : Direction) (fuel : Nat) : Option Nat :=
  findFrom (fun o => o.next r) (fun o => queryWith reach cap (Extent.ofSeed s) o r) (Scan.init s) 0 fuel

theorem seek_exact (reach cap : Nat) (s : FiniteState) (r : Direction) (fuel j : Nat) :
    seek reach cap s r fuel = some j ↔
      j≤fuel ∧ queryWith reach cap (Extent.ofSeed s) (observe s r j) r = true ∧
      ∀ i<j, queryWith reach cap (Extent.ofSeed s) (observe s r i) r = false := by
  unfold seek
  change findFrom _ _ (observe s r 0) 0 fuel = some j ↔ _
  rw [findFrom_exact _ _ (observe s r) (fun _ => rfl)]
  simp

theorem witness_of_sparse_cut (reach cap : Nat) (s : FiniteState) (r : Direction) (X : Int) (n : Nat)
    (hx : (rotateState r s.toState).pos.1<X)
    (hf : ∀ p : Point, X≤p.1 → (rotateState r s.toState).board p=false)
    (hr : X+reach≤(run (rotateState r s.toState) n).pos.1)
    (hc : (eastEntries X (rotateState r s.toState) n).length≤cap) :
    ∃ j≤n, queryWith reach cap (Extent.ofSeed s) (observe s r j) r = true := by
  let t := rotateState r s.toState
  obtain ⟨j,hj,he⟩ := hit_x t (X+reach) (by change t.pos.1<X at hx; omega) n hr
  have he' : (run t j).pos.1-reach=X := by omega
  refine ⟨j,hj,(queryWith_exact reach cap s r j).2 ?_⟩
  change (t.pos.1 < (run t j).pos.1-reach ∧ _) ∧ _
  rw [he']
  exact ⟨⟨hx,hf⟩,Nat.le_trans (eastEntries_mono X t hj) hc⟩

theorem octet_seek_sound (s : FiniteState) (r : Direction) (fuel j : Nat)
    (h : seek 18 8 s r fuel=some j) :
    (∃ T, StandardHighwayFrom s.toState T (rotatePoint (inverseRotation r) (2,2))) ∨
    (∃ T, StandardHighwayFrom s.toState T (rotatePoint (inverseRotation r) (2,-2))) := by
  have hh := ((seek_exact 18 8 s r fuel j).1 h).2.1
  obtain ⟨⟨hx,hf⟩,hc⟩ := (queryWith_exact 18 8 s r j).1 hh
  exact Octet.rotated_sparse_cut r hx hf (by omega) hc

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

theorem seek_complete (reach cap : Nat) (s : FiniteState) (r : Direction) (X : Int) (fuel : Nat)
    (hx : (rotateState r s.toState).pos.1<X)
    (hf : ∀ p : Point, X≤p.1 → (rotateState r s.toState).board p=false)
    (hr : X+reach≤(run (rotateState r s.toState) fuel).pos.1)
    (hc : (eastEntries X (rotateState r s.toState) fuel).length≤cap) :
    ∃ j, seek reach cap s r fuel=some j := by
  obtain ⟨j,hj,hq,hfirst⟩ := first fuel (witness_of_sparse_cut reach cap s r X fuel hx hf hr hc)
  exact ⟨j,(seek_exact reach cap s r fuel j).2 ⟨hj,hq,hfirst⟩⟩

#print axioms queryWith_exact
#print axioms seek_exact
#print axioms witness_of_sparse_cut
#print axioms octet_seek_sound
#print axioms seek_complete

end LangtonsAnt.FreshPieces.CutSearch
